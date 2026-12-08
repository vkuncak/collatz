#!/usr/bin/env python3
"""Render the report's finite portraits using the actual explorer kernel.

Requires Node.js and Pillow. This generates figures; it is not a basin or
escape-set certification and does not exercise a browser.
"""
from pathlib import Path
import hashlib
import json
import subprocess

from PIL import Image


def main() -> None:
    component = Path(__file__).resolve().parent
    repo = component.parents[1]
    html = repo / "complex-explorer/index.html"
    output = component / "figures"
    output.mkdir(exist_ok=True)
    parameters = {
        "iterations": 120,
        "cutoff": 1_000_000,
        "colorMode": "basins",
        "cx": 1.45,
        "cy": 0,
        "span": 4.5,
        "width": 768,
        "height": 512,
    }
    node_source = r"""
const fs = require("fs");
const vm = require("vm");
const html = fs.readFileSync(process.argv[1], "utf8");
const script = html.match(/<script>([\s\S]*?)<\/script>/)[1];
const split = script.indexOf("\n(()=>{");
if (split < 0) throw new Error("Could not locate explorer UI boundary");
const exports = vm.runInNewContext(
  script.slice(0, split) + "\n;({createKernel, EXPLORER_CONFIG});"
);
const options = JSON.parse(process.argv[2]);
const kernel = exports.createKernel(exports.EXPLORER_CONFIG.numerics);
process.stdout.write(Buffer.from(kernel.tile(options, 0, options.height)));
"""
    figures = []
    for map_name in ("F", "G"):
        options = {**parameters, "map": map_name}
        result = subprocess.run(
            ["node", "-e", node_source, str(html), json.dumps(options)],
            check=True,
            stdout=subprocess.PIPE,
        )
        pixels = result.stdout
        expected = options["width"] * options["height"] * 4
        if len(pixels) != expected:
            raise RuntimeError(f"Expected {expected} RGBA bytes, got {len(pixels)}")
        image = Image.frombytes(
            "RGBA", (options["width"], options["height"]), pixels
        ).convert("RGB")
        path = output / f"complex_{map_name}.png"
        image.save(path)
        figures.append({
            "map": map_name,
            "file": path.relative_to(component).as_posix(),
            "parameters": options,
            "rgba_sha256": hashlib.sha256(pixels).hexdigest(),
            "png_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        })
    record = {
        "scope": "Finite numerical portraits from the explorer kernel; no browser or basin certification.",
        "html_sha256": hashlib.sha256(html.read_bytes()).hexdigest(),
        "node_version": subprocess.check_output(["node", "--version"], text=True).strip(),
        "figures": figures,
    }
    (component / "figure_receipt.json").write_text(
        json.dumps(record, indent=2) + "\n"
    )
    print(f"Rendered {len(figures)} portraits from {html.relative_to(repo)}")


if __name__ == "__main__":
    main()
