"""Fusion script: export the tagged chassis to design.json.

Run from Fusion (Utilities > Scripts and Add-Ins), or from an MCP agent:

    import sys; sys.path.insert(0, "<path to this folder>")
    from fsae_export.fusion_adapter import export_active_design
    export_active_design("/path/to/design.json")
"""

import os
import sys
import traceback

import adsk.core

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

# Fusion keeps modules loaded between runs; drop ours so edits take effect.
for _name in [m for m in sys.modules if m == "fsae_export" or m.startswith("fsae_export.")]:
    del sys.modules[_name]

from fsae_export.core import ExportError  # noqa: E402
from fsae_export.fusion_adapter import export_active_design  # noqa: E402


def run(context):
    ui = adsk.core.Application.get().userInterface
    try:
        dialog = ui.createFileDialog()
        dialog.title = "Export design.json"
        dialog.filter = "design.json (*.json)"
        if dialog.showSave() != adsk.core.DialogResults.DialogOK:
            return
        warnings = export_active_design(dialog.filename)
        message = f"Wrote {dialog.filename}"
        if warnings:
            message += "\n\nWarnings:\n" + "\n".join(warnings)
        ui.messageBox(message)
    except ExportError as e:
        ui.messageBox("Export failed:\n\n" + "\n".join(e.problems))
    except Exception:
        ui.messageBox("Export failed with an unexpected error:\n\n" + traceback.format_exc())
