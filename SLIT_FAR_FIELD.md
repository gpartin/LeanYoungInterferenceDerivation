# Far-field handoff from the live slit encounter

The release gate is the far-screen fringe pattern from the actual exact
V3.7 history of the two apertures. This requires a local downstream
detector, a range or refinement limit, and a nonzero single-aperture
reference. No outgoing profiles, frozen material, fitted phases or
free-propagation restarts may satisfy this gate.

Sources inspected before the proof:

- `120beb0aedbf55bd739d0be0a7afdea29f5035a3` in this repo supplies
  `LiveSlits.encounter`, the exact data for the transient, and
  `two_local_outputs`, the short single-launch control.
- That revision also supplies `Causality.causal_box` and
  `reinforcement_factor`. The former controls the aperture interaction
  before their causal cones meet. The latter converts a *derived* shift of
  the measured field to the Young factor.
- `OutgoingScreen.screen_family` at
  `2c317021fdc68409bb4e099621270bee611c219a` requires prepared compact
  spherical launches on a homogeneous transverse reference. The live
  openings are infinite strips, the wall has nonzero Ψ and the earlier
  theorem does not identify the two outgoing histories.
- C19Core stays at `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`.
  The C19Workspace shared-cache preflight passed. The discovery command
  hit unregistered neighboring checkouts. Direct source inspection and
  the public PR search cover the sources named above.

The finite-window repair is to prove, from native causality and translation,
that the actual solid-wall-subtracted output is exactly a pair of translates
before the cones overlap. The finite angular Fourier readout is then
computable from that same history. A separate large-range propagation test
must determine whether it transfers to a local screen.

## Lean result

`SlitDirectional.causal_aperture_split` applies throughout the first six
layers. Before the two causal cones overlap, the simultaneous-open excess
equals the sum of the single-open excesses. Translation equivariance of the
full two-field update gives an exact 24-cube shift between the single-open
controls for every layer. With the finite Fourier receiver covering their
causal support, `angular_window_young` gives the exact intensity multiplier
`4 cos²(12k)`, with the same temporal weights for both openings. The
earlier `opening_advantage` supplies a nonzero spatial signal on that row.

`SlitScreenTransfer.local_screen_error` bounds the intensity discrepancy at
one downstream site in terms of two directly defined complex amplitude errors.
One compares the simultaneous-open measurement with the sum of the two
single-open measurements. The other compares the relative propagation phase
with the angular law. A distant-screen theorem still requires decay of these
errors relative to a nonzero reference, through causal overlap and propagation.

## Cause and attempted repairs

The original step of 1/16 drove the wall past a field magnitude of one million
by layer 9 both with and without illumination. The no-wall control stayed
bounded over the test. Lean verifies that at radial χ = 24 the native radial
well alone exceeds the local scalar centered-step threshold at step 1/16.
The coupled wall also has material and neighbor terms, so that calculation
identifies a stiffness risk. The independent no-incident run and step
refinement isolate the observed failure to the wall-and-update combination.

The smaller step of 1/256, keeping the current wall profile and its initial
finite-difference rates, stayed bounded over the tested interval. At depths 30
and 60, the first nominal dark fringe improved from 0.474 to 0.284 in
normalized intensity. The finite-position Young target was 0.007 at depth 60.
Reducing the incident amplitude by a factor of ten gave 0.825 at the same
depth. Relative non-additivity rose to 25% in that weaker run. Correcting the
angular target for C19 lattice dispersion changed its depth-60 RMS shape
discrepancy from 0.677 to 0.678. The weak launch and lattice phase correction
therefore leave the propagation gap open in this test.

An alternate wall preparation starts the material Ψ in rotation with χ set to
its bulk balance. It retains two live fields, the slit geometry and the V3.7
update. With one narrow-band incoming pulse it gave the following diagnostic
at step 0.025. A bright center has ideal normalized intensity 2.

| Screen depth in cubes | Center | First nominal dark fringe | RMS shape discrepancy | Relative non-additivity |
| ---: | ---: | ---: | ---: | ---: |
| 45 | 2.014 | 0.219 | 0.392 | 0.84% |
| 65 | 2.016 | 0.118 | 0.260 | 0.71% |
| 80 | 2.017 | 0.082 | 0.135 | 0.66% |

These tests use coordinate detectors and translation invariance along
the slit length. They exercise the periodic, three-dimensional C19 stencil
in that invariant geometry. They give finite-distance diagnostics for a
distinct preparation. Fixed-physical-scale refinement and a local propagation
bound for the original barrier remain open.

Run the diagnostics with the following commands from the repository root.

```text
python experiments/live_slit_far_field.py original --step 0.0625 --duration 2
python experiments/live_slit_far_field.py timestep --step 0.00390625
python experiments/live_slit_far_field.py timestep --step 0.00390625 --amplitude 0.1
python experiments/live_slit_far_field.py balanced --step 0.025
```
