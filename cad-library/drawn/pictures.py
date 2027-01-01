#!/usr/bin/env python3
"""Shaded pictures of our own parts, each separate body in its own colour: writes cad-library/drawn.png.

    python3 cad-library/drawn/pictures.py

Needs numpy, trimesh, vtk and Pillow.
"""
import json
from pathlib import Path

import numpy as np
import trimesh
import vtk
from PIL import Image, ImageDraw
from vtk.util.numpy_support import numpy_to_vtk, numpy_to_vtkIdTypeArray, vtk_to_numpy

LIB = Path(__file__).resolve().parents[1]
COLOURS = ((0.76, 0.78, 0.81), (0.35, 0.55, 0.80), (0.87, 0.62, 0.27), (0.45, 0.68, 0.45), (0.80, 0.42, 0.40), (0.60, 0.52, 0.76), (0.32, 0.32, 0.36))
SIZE, LABEL = 440, 24


def surface(m):
    data, points, cells = vtk.vtkPolyData(), vtk.vtkPoints(), vtk.vtkCellArray()
    points.SetData(numpy_to_vtk(np.asarray(m.vertices, float), deep=1))
    faces = np.asarray(m.faces, np.int64)
    cells.SetData(3, numpy_to_vtkIdTypeArray(faces.ravel().copy(), deep=1))
    data.SetPoints(points)
    data.SetPolys(cells)
    return data


def view(path, toward):
    """The part seen from the direction `toward`, filling a square picture."""
    bodies = sorted(trimesh.load(path).split(only_watertight=False), key=lambda m: -m.volume)
    window, scene = vtk.vtkRenderWindow(), vtk.vtkRenderer()
    window.SetOffScreenRendering(1)
    window.SetSize(SIZE * 2, SIZE * 2)
    window.AddRenderer(scene)
    scene.SetBackground(1, 1, 1)
    for i, m in enumerate(bodies):
        normals, edges = vtk.vtkPolyDataNormals(), vtk.vtkFeatureEdges()
        for f in (normals, edges):
            f.SetInputData(surface(m))
            f.SetFeatureAngle(28)
        edges.BoundaryEdgesOff()
        edges.ColoringOff()
        for f, colour in ((normals, COLOURS[i % len(COLOURS)]), (edges, (0.1, 0.1, 0.12))):
            mapper, actor = vtk.vtkPolyDataMapper(), vtk.vtkActor()
            mapper.SetInputConnection(f.GetOutputPort())
            mapper.ScalarVisibilityOff()
            actor.SetMapper(mapper)
            actor.GetProperty().SetColor(*colour)
            actor.GetProperty().SetAmbient(0.15)
            scene.AddActor(actor)
    d = -np.array(toward, float) / np.linalg.norm(toward)
    right = np.cross(d, [0, 0, 1])
    right /= np.linalg.norm(right)
    up = np.cross(right, d)
    p = np.vstack([m.vertices for m in bodies])
    x, y = p @ right, p @ up
    at = right * (x.max() + x.min()) / 2 + up * (y.max() + y.min()) / 2 + d * (p @ d).mean()
    cam = scene.GetActiveCamera()
    cam.ParallelProjectionOn()
    cam.SetFocalPoint(*at)
    cam.SetPosition(*(at - 2000 * d))
    cam.SetViewUp(*up)
    cam.SetParallelScale(max(np.ptp(x), np.ptp(y)) / 2 * 1.05)
    cam.SetClippingRange(1, 4000)
    window.Render()
    grab = vtk.vtkWindowToImageFilter()
    grab.SetInput(window)
    grab.ReadFrontBufferOff()
    grab.Update()
    image = grab.GetOutput()
    wide, high, _ = image.GetDimensions()
    pixels = vtk_to_numpy(image.GetPointData().GetScalars()).reshape(high, wide, -1)[::-1, :, :3]
    return Image.fromarray(pixels.copy()).resize((SIZE, SIZE), Image.LANCZOS)


def main():
    parts = {k: e for k, e in json.loads((LIB / "library.json").read_text())["parts"].items() if "sizes" in e}
    across = 6
    sheet = Image.new("RGB", (across * SIZE, -(-len(parts) // across) * (SIZE + LABEL)), "white")
    draw = ImageDraw.Draw(sheet)
    for k, (name, e) in enumerate(parts.items()):
        left, high = k % across * SIZE, k // across * (SIZE + LABEL)
        toward = (-1, -0.9, 0.6) if e["kind"] in ("radiator", "steeringRack", "steeringQuickRelease", "connector") else (1, 0.9, 0.65)
        sheet.paste(view(LIB / e["file"], toward), (left, high + LABEL))
        draw.text((left + 8, high + 8), name, fill="black")
    sheet.save(LIB / "drawn.png", optimize=True)


if __name__ == "__main__":
    main()
