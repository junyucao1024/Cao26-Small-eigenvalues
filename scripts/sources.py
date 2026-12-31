#!/usr/bin/env python3
"""Check the vendored Lean sources offline, or record a reviewed local change.

    python3 scripts/sources.py
    python3 scripts/sources.py --li24 /path/to/Li24-Uniform-Skoda-integrability
    python3 scripts/sources.py --update --calabiyau /path/to/calabi-yau

The optional checkout supplies original bytes via git archive at the pinned
commit. Without it the existing CalabiYau upstream hashes remain fixed.
"""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LICENSES = ROOT / "vendor-licenses"
VENDOR = ROOT / "vendor"
INDEX = LICENSES / "sources.json"
LIBRARIES = {
    "CalabiYau": "calabiyau", "Comparator": "calabiyau",
    "UniformSkoda": "li24", "OAI": "openai-math",
    "PshLines": "pshd-lean", "Hironaka": "hironaka",
}
# Split modules share the original file's hash.
SPLITS = {
    "CalabiYau/Geometry/Manifold/Tensor/Alternating/Wedge": ["Permutation", "Product"],
    "CalabiYau/Analysis/Parabolic/Euclidean/HeatPotential/Schauder": ["Space", "Time"],
}
ORIGINAL = {f"{orig}/{child}.lean": f"{orig}.lean"
            for orig, children in SPLITS.items() for child in children}
ORIGINAL["UniformSkoda/TestFunction/DivisorUnit.lean"] = "UniformSkoda/TestFunction/DivisorTransition.lean"
ORIGINAL["UniformSkoda/Orbifold/Hyperplane.lean"] = "UniformSkoda/Orbifold/Germ.lean"
DG = "calabiyau/licenses/differential-geometry"
DEGIORGI = "calabiyau/licenses/DeGiorgi"
CY_NOTICES = ("LICENSE", "NOTICE", "licenses/differential-geometry/LICENSE",
              "licenses/differential-geometry/NOTICE", "licenses/DeGiorgi/LICENSE",
              "licenses/DeGiorgi/MODIFICATIONS.md")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def source_record(library):
    text = (LICENSES / library / "SOURCE.txt").read_text(encoding="utf-8")
    entries = dict(line.split(": ", 1) for line in text.splitlines() if ": " in line)
    url = entries["Source"]
    if not url.startswith("https://github.com/"):
        raise SystemExit(f"Expected a GitHub source for {library}")
    if not (LICENSES / library / "LICENSE").is_file():
        raise SystemExit(f"Missing license for {library}")
    if not re.fullmatch("[0-9a-f]{40}", entries["Commit"]):
        raise SystemExit(f"Unpinned source for {library}")
    return f"{url}/blob/{entries['Commit']}/"


def calabiyau_hashes(checkout):
    if not checkout:
        old = read(INDEX)["files"]
        return {r["path"]: r["sha256"] for r in old.values() if r["source"] == "calabiyau"}
    rev = source_record("calabiyau").rstrip("/").split("/")[-1]
    for path in CY_NOTICES:
        raw = subprocess.check_output(["git", "-C", checkout, "show", f"{rev}:{path}"])
        if raw != (LICENSES / "calabiyau" / path).read_bytes():
            raise SystemExit(f"Upstream CalabiYau notice mismatch {path}")
    with tempfile.TemporaryFile() as tmp:
        subprocess.run(["git", "-C", checkout, "archive", rev, "CalabiYau", "Comparator"],
                       check=True, stdout=tmp)
        tmp.seek(0)
        with tarfile.open(fileobj=tmp) as tar:
            originals = {m.name: digest(tar.extractfile(m).read()) for m in tar
                         if m.isfile() and m.name.endswith(".lean")}
    print(f"calabiyau   {len(originals)} original modules read at {rev}, "
          f"{len(CY_NOTICES)} notices matched")
    return originals


def extraction(file, roots):
    """Preserve the earlier path as well as the immediate CalabiYau parent."""
    chain = []
    for url, commit, path in re.findall(r"^-- Extracted from (\S+) @ (\w+): (.+)$",
                                        file.read_text(encoding="utf-8"), re.M):
        if f"{url.removesuffix('.git')}/blob/{commit}/" != roots[DG]:
            raise SystemExit(f"Unknown extraction source in {file}")
        chain.append({"source": DG, "path": path})
        if path.startswith("DifferentialGeometry/External/DeGiorgi/"):
            chain.append({"source": DEGIORGI, "path": path.removeprefix("DifferentialGeometry/External/")})
    return chain


def inventory(checkout):
    cy = calabiyau_hashes(checkout)
    li24 = read(LICENSES / "li24/upstream.json")
    analysis = read(LICENSES / "upstream.json")["modules"]
    hironaka = (read(LICENSES / "hironaka/upstream.json")
                if (VENDOR / "Hironaka").exists() else {})
    records, roots = {}, {src: source_record(src) for src in (DG, DEGIORGI)}
    for file in sorted(VENDOR.rglob("*.lean")):
        key = file.relative_to(VENDOR).as_posix()
        name = ORIGINAL.get(key, key)
        lib = LIBRARIES[key.split("/", 1)[0]]
        if lib not in roots:
            roots[lib] = source_record(lib)
        path = name
        module = name[:-5].replace("/", ".")
        if lib == "calabiyau":
            upstream = cy[name]
        elif lib == "hironaka":
            upstream = hironaka[name]["sha256"]
        elif lib == "li24":
            upstream = li24[module]
        else:
            upstream = analysis[module]
            if lib == "openai-math":
                path = "lean/" + name
        local = digest(file.read_bytes())
        row = {"source": lib, "path": path, "sha256": upstream}
        if local != upstream:
            row["modified_sha256"] = local
        if lib == "hironaka" and hironaka[name]["changed"] != (local != upstream):
            raise SystemExit(f"Hironaka change flag mismatch for {name}")
        if lib == "calabiyau" and (chain := extraction(file, roots)):
            row["extracted_from"] = chain
        if key == "UniformSkoda/Snc/FibrePotential.lean":
            row["also_from"] = [{"source": lib, "path": "UniformSkoda/Forms/FSPoleLog.lean",
                                 "sha256": li24["UniformSkoda.Forms.FSPoleLog"]}]
        records[key] = row
    # Split files and extracted lemmas are accounted for by their original modules.
    source_modules = {item["path"][:-5].replace("/", ".")
                      for row in records.values() for item in (row, *row.get("also_from", []))
                      if item["source"] == "li24"}
    if set(li24) != source_modules:
        raise SystemExit("UniformSkoda module set differs from the snapshot")
    if set(analysis) != {name[:-5].replace("/", ".") for name, row in records.items()
                         if row["source"] in ("openai-math", "pshd-lean")}:
        raise SystemExit("Analysis module set differs from the snapshot")
    if not checkout and set(cy) != {r["path"] for r in records.values() if r["source"] == "calabiyau"}:
        raise SystemExit("CalabiYau module set differs from the snapshot")
    notices = {LICENSES / "calabiyau" / path for path in CY_NOTICES}
    for lib in (*LIBRARIES.values(), DG, DEGIORGI, "palomar-template"):
        source_record(lib)
        notices.update(LICENSES / lib / name for name in ("SOURCE.txt", "LICENSE"))
    notices.add(LICENSES / "li24/NOTICE")
    if (LICENSES / "li24/LICENSE").read_bytes() != (ROOT / "LICENSE").read_bytes():
        raise SystemExit("Unexpected project license")
    if not (ROOT / "NOTICE").read_text(encoding="utf-8").startswith("SmallEigenvalues\n\nCopyright (c) 2026 Junyu Cao\n"):
        raise SystemExit("Unexpected project attribution")
    if set(hironaka) != {r["path"] for r in records.values() if r["source"] == "hironaka"}:
        raise SystemExit("Hironaka module set differs from the source list")
    for key, record in records.items():
        if "modified_sha256" in record and record["source"] == "li24":
            if "Adapted from Li24" not in (VENDOR / key).read_text(encoding="utf-8").splitlines()[0]:
                raise SystemExit(f"Missing Li24 adaptation notice in {key}")
    return {"roots": roots, "files": records,
            "notices": {p.relative_to(LICENSES).as_posix(): digest(p.read_bytes()) for p in sorted(notices)}}


def check_originals(data, args):
    """Optional second check against the supplied original directories."""
    for src in ("hironaka", "openai-math", "pshd-lean", "li24"):
        folder = getattr(args, src.replace("-", "_"))
        if not folder:
            continue
        if (folder / "LICENSE").read_bytes() != (LICENSES / src / "LICENSE").read_bytes():
            raise SystemExit(f"Upstream license mismatch in {src}")
        if src == "li24":
            revision = data["roots"][src].rstrip("/").split("/")[-1]
            if subprocess.check_output(["git", "-C", folder, "rev-parse", "HEAD"], text=True).strip() != revision:
                raise SystemExit("Unexpected Li24 commit")
            if (folder / "NOTICE").read_bytes() != (LICENSES / src / "NOTICE").read_bytes():
                raise SystemExit("Li24 notice mismatch")
        paths = {}
        for row in data["files"].values():
            for record in (row, *row.get("also_from", [])):
                if record["source"] == src:
                    paths[record["path"]] = record["sha256"]
        for name, expected in paths.items():
            if digest((folder / name).read_bytes()) != expected:
                raise SystemExit(f"Original source mismatch {folder / name}")
        print(f"{src}   {len(paths)} distinct originals matched")
    if args.trees:
        for src in (DG, DEGIORGI):
            tree = read(args.trees / (Path(src).name + ".json"))
            if tree["truncated"] or tree["sha"] != data["roots"][src].split("/")[-2]:
                raise SystemExit(f"Unexpected source tree for {src}")
            files = {r["path"]: r["sha"] for r in tree["tree"] if r["type"] == "blob"}
            paths = {r["path"] for row in data["files"].values()
                     for r in row.get("extracted_from", []) if r["source"] == src}
            if not paths or not paths <= files.keys():
                raise SystemExit(f"Extraction path mismatch {src} {paths - files.keys()}")
            for name in (["LICENSE", "NOTICE"] if src == DG else ["LICENSE"]):
                b = (LICENSES / src / name).read_bytes()
                if hashlib.sha1(f"blob {len(b)}\0".encode() + b).hexdigest() != files[name]:
                    raise SystemExit(f"Nested source notice mismatch {src}/{name}")
            print(f"{src}   {len(paths)} distinct paths and upstream notices matched")


def check_packages():
    packages = read(ROOT / "lake-manifest.json")["packages"]
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    if toolchain != "leanprover/lean4:v4.37.1":
        raise SystemExit(f"Unexpected project toolchain {toolchain}")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    if not version.startswith("Lean (version 4.37.1,"):
        raise SystemExit(f"Wrong Lean release {version}")
    for package in packages:
        path = ROOT / ".lake/packages" / package["name"]
        git = ["git", "-C", path]
        head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
        changed = subprocess.check_output([*git, "status", "--porcelain", "-uno"])
        if head != package["rev"] or changed or not (path / "LICENSE").is_file():
            raise SystemExit(f"Unexpected checkout or missing license in {path}")
        if package["name"] == "mathlib":
            pinned = subprocess.check_output([*git, "show", head + ":lean-toolchain"], text=True)
            if pinned.strip() != toolchain:
                raise SystemExit("Mathlib and project toolchain differ")
        for name in ("Challenge", "Solution"):
            if (path / name).exists() or (path / (name + ".lean")).exists():
                raise SystemExit(f"Possible module collision {path}/{name}")
    print(version.strip())
    print(f"{len(packages)} pinned Lake checkouts and licenses checked")


def lake_sources():
    packages = sorted(read(ROOT / "lake-manifest.json")["packages"], key=lambda x: x["name"])
    text = ["Lake dependencies pinned in lake-manifest.json",
            "Each dependency is fetched by Lake. Its license is in the linked source tree.", ""]
    for pkg in packages:
        link = f"{pkg['url'].removesuffix('.git')}/tree/{pkg['rev']}"
        text.append(f"{pkg['name']}  {link}")
    return "\n".join(text) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true")
    parser.add_argument("--calabiyau", type=Path, help="checkout with the pinned commit")
    for src in ("hironaka", "openai-math", "pshd-lean", "li24"):
        parser.add_argument("--" + src, type=Path, help="source directory from the inventory")
    parser.add_argument("--trees", type=Path, help="directory with the two recursive Git tree JSON files")
    parser.add_argument("--packages", action="store_true", help="check Lake package worktrees")
    args = parser.parse_args()
    data = inventory(args.calabiyau)
    check_originals(data, args)
    if args.packages:
        check_packages()
    lake = LICENSES / "lake/SOURCE.txt"
    if args.update:
        INDEX.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        lake.parent.mkdir(exist_ok=True)
        lake.write_text(lake_sources(), encoding="utf-8")
    previous = read(INDEX)
    if data != previous:
        if data["roots"] != previous["roots"]:
            print("Changed source roots")
        if data["notices"] != previous.get("notices"):
            print("Changed license or notice")
        for k in sorted(set(data["files"]) | set(previous["files"])):
            if data["files"].get(k) != previous["files"].get(k):
                print("Changed source:", k)
        raise SystemExit("Vendor inventory mismatch")
    if lake.read_text(encoding="utf-8") != lake_sources():
        raise SystemExit("Lake revision mismatch")
    for src in sorted(LICENSES.rglob("LICENSE")):
        if not src.with_name("SOURCE.txt").is_file():
            raise SystemExit(f"Missing source record next to {src}")
    counts = Counter(r["source"] for r in data["files"].values())
    print(f"{len(data['files'])} vendored files checked", dict(counts))


if __name__ == "__main__":
    main()
