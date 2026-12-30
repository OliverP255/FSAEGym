# Drivetrain

Engine mounts, differential mounts, chain drive, chain guard and half shafts, designed as solids.

| file | what |
|---|---|
| `drivetrain.py` | every made part, and the makers' models of the bought ones in their places; prints chain, shaft and joint numbers |
| `mounts_fea.py` | strength of the carriers, brackets, bolts and the frame tubes they hang on |

```bash
python3 drivetrain.py              # chain length, loads, shaft lengths, joint angles over the wheel travel
python3 drivetrain.py --export     # also writes the made parts as STEP files
python3 mounts_fea.py              # stresses (a few minutes on a busy machine)
```

They need `build123d`; the stresses also need `gmsh` and CalculiX's `ccx`. mm; the car's axes. `../car-assembly/` puts the same solids in the whole car.

## Parts

| part | made or bought | what |
|---|---|---|
| differential | bought | TRE MK2 single drive with a Quaife ATB unit; Taylor Race's own packaging model |
| left carrier | made | 7075-T6 plate, 12 to 15 mm, bolted straight to the engine's two rear left bosses. The chain pulls the differential towards the engine, so most of the pull stays inside this one part and does not load the frame |
| right carrier | made | 7075-T6 plate on tabs on the frame tubes RDX and EMR_X |
| chain adjusters | made | an eccentric ring in each carrier, clamped by a pinch bolt; turning both moves the differential back by up to 6.8 mm (1.5% chain wear) |
| front engine brackets | made | 3 mm 4130 channels from the front hangers to EMF_L and EMF_R |
| rear engine tabs | made | 3 mm 4130 tabs on RDX and EMR_X; one M10 bolt right through at each height |
| sprockets | made | 14 and 40 teeth for 520 chain, with ASA tooth shapes. The driven one bolts to the differential with six 3/8 in bolts |
| chain | bought | 520, 58 links; the differential stands where a new chain just closes |
| chain guard | made | 2.66 mm steel all round the chain, 51 mm wide (three chain widths), in two halves so that the chain can come out; bolted to the left carrier, so it stays in line with the chain |
| finger guard | made | 1.5 mm steel with 10 mm holes over the output sprocket |
| half shafts | bought, cut | Taylor Race 20-tooth shafts: left 401 mm from the 16 in blank, right 480 mm from the 20 in blank |
| tripods, boots | bought | Taylor Race |
| outer housings | bought | RCV D4484 |

The makers' files may not be passed on. `inputs/cad/SOURCES.md` says where to get them.

## Results

| check | result |
|---|---|
| chain tension | 9.8 kN in first gear, 14.6 kN with a clutch drop (ESTIMATE torque) |
| bearing loads, clutch drop | 20.7 kN left, 6.1 kN right, the other way |
| left carrier | 302 MPa; 7075-T6 yields at 503 MPa (ESTIMATE). Its bearing tips by 0.44 degrees and moves 1.1 mm sideways; two thirds of that in steady first gear |
| right carrier | 74 MPa |
| front engine bracket | 109 MPa |
| engine bolts | 13.2 kN on the lower rear M10, which yields at 31 kN |
| frame tubes | 253 MPa in RDX with a clutch drop, 181 MPa cornering on power; 4130 yields at 435 MPa, less beside a weld |
| half shafts | joints at most 7.9 degrees over the wheel travel; tripods 19 to 25 mm deep in 43 mm housings |

The first left carrier had its arms 4 mm inboard of the bearing. The chain's pull then tipped the bearing by a degree and the part reached 506 MPa, so the arms were made thicker and moved outboard.

## Not settled

- **Engine.** The mounting points and the casing come from a community model of an older CBR600RR. That model leaves no room for the chain's front end at the casing, though the real engine turns a larger 16-tooth sprocket there. Measure the engine before making the carriers, brackets or guard.
- **Joints.** Taylor's tripods in RCV's housings: the track sizes agree in both models (25.7 mm on a 20.3 mm radius). Ask both makers before buying.
- **Loads.** First gear, final drive, 60 N m from the engine and 1.5 times that for a clutch drop are ESTIMATE.
- **Not calculated:** welds, bolt preload, the bolts' holes in the engine, sprocket teeth, half shaft strength, fatigue.
- **Price.** The parts list uses the "high" row for the half shafts (USD 1,200). RCV's price for D4484 was not found.
