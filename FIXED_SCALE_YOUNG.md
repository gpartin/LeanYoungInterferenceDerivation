# Young fringes at a fixed measured scale

The requested result concerns one upstream packet and the same three live
material layers with two aligned openings. The cube variables remain the
complex V3.7 Ψ and χ fields with their centered evolution. The detector
combines complex carrier readings from one both-open history before taking
power. The optical comparison is a Young fringe factor times a nonzero
single-aperture envelope, with any finite-distance approximation accounted
for separately. A sealed, single-slit, or prepared outgoing history does
not enter the raw detector.

## Discovery and proof gates

The owner revision at discovery was `1506f3c`. The pinned C19Core at
`c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7` provides
`full_vector_convergence`, `full_vector_rate`, and `vector_block_error`
in AreaConvergence. Both V3.7 rows and the area term are present.
The rate requires independent Taylor bounds for the channels and a
uniform bound on elapsed native time. The transport time across a fixed
measured screen distance grows in native ticks as the mesh shrinks.
`periodic_twoChi_slow_phases` and `sample_fixed_measured_time` give
measured-time limits for their exact periodic carrier families.
These families have no localized incoming packet or material interface.
`Sampling.sampled_residual` and the outgoing-screen certificates at the
owner pin apply to the free transverse exterior or prepared data.
`SlitDirectional.causal_aperture_split` uses a short-time blocked-shot
subtraction and cannot serve as the raw detector.

The required `before` searches were run in the default and registered
workspaces. Missing registry checkouts are a coverage gap. Cached local
discovery matched the named Core phase result and axis and optical
references. Public refresh failed because GitHub DNS was unavailable;
the comparison uses the local pinned commit and does not infer public
absence. The action lock and specification are the same as the hashes in
[the earlier certificate](SLIT_FAR_FIELD.md#direct-enclosure-using-the-full-native-force).

The next gate is a family of exact native histories with material layer
thickness, openings, wavelength, launch envelope and screen distances
held fixed relative to the incident phase pitch. In the coordinate
diagnostic, a refinement factor multiplies the number of sites across
each of those distances. The incoming pitch and temporal phase set the
candidate wavelength and clock on the same carrier. A separate internal
clock/ruler transfer is needed to claim measured units beyond those
carrier ratios. The aperture-edge response must follow from native
preparation and live propagation. The limit must retain its raw exterior
field, including wall leakage. Neither a smooth field across a sharp
edge nor two phase-matched outgoing waves may be assumed to pass that
gate. Coarse-grained weak estimates are the proposed repair.

## Fixed-geometry control

One run reproduced the original coordinate screen. In the second, each
original length was represented by twice as many cells, with the wall
balanced anew using the same axial spring equation. The carrier wavelength
was 9 and 18 cells respectively, the slit separation 24 and 48 cells,
and the wall-to-screen distance 100 and 200 cells. The same native time
increment and local amplitude were used. Carrier demodulation and
spatial averaging preceded taking power. No reference run was subtracted.
The ramp in cell count was applied to wall thickness and plane spacing as
well as to the screen geometry.

The same local launch can also be prepared with a density-preserving axial
companion. Its upstream transverse sample is unchanged. The axial value
is the positive square root that keeps the total χ density equal to the
prepared background at launch. This preparation tests the independent
restoring contribution of adding a transverse field on top of an
unchanged axial field. It leaves the material state exactly the same.
It is a second preparation, not a projection enforced during the flight.

| Grid | Native updates | First raw minimum | Minimum / center power | RMS to optical comparison |
| --- | ---: | ---: | ---: | ---: |
| 390 × 224 | 7,015 | 19 | 0.01773 | 0.04054 |
| 780 × 448 | 14,030 | 19 | 0.01136 | 0.02124 |

The twofold row uses a centered detector footprint with half weights at
its two edge samples. An earlier one-sided placement gave an apparent
minimum at 20. Centering restored left-right symmetry of the measured
profile to 2e-14. The RMS comparison over offsets −40 through 40 uses a
fixed width-11 diffraction envelope and the two geometric path lengths
to the screen. It is a comparison to the optical prediction, not a fit
or a premise of the native update. Two mesh values do not prove a
limit. The density-preserving launch gave 0.01772989 at the first
minimum on the baseline grid, compared with 0.01772990 for the original
launch. This removes one possible launch artefact at this tested scale
without resolving the long measured-time wall problem.

Direct exit traces were also measured from the original both-open
history. At depths 71 and 75 the tone outside the two aperture
footprints had 18.7% and 33.1% of the full exit-line norm. The
corresponding projected contributions at the first dark direction
were only 0.76% and 0.55% of the on-axis amplitude. The translated
aperture mismatch contributed 0.87% and 0.74% in those units. Spatial
power outside an opening includes diffraction after exit. These
numbers do not identify it all with wall transmission. They motivate
carrying the complex detector projection through the estimates.

At twice the resolution the outside norm fractions at the same exit planes
rose to 20.6% and 36.7%. Their projections at the first dark direction
fell to 0.013% and 0.30% of the on-axis amplitude. The translated mismatch
at that direction was 0.83% and 0.54%. This distinguishes cancellation in
a particular direction from small spatial amplitude everywhere.

## Lean continuum handoff

`FixedScaleWall.exists_equilibrium` selects a force-balanced periodic
axial startup at every resolution. `flight_is_native` embeds the four
complex sheet components into the exact V3.7 evolution and
`no_outgoing_seed` verifies the upstream-only signal. The mesh pitch
tends to zero while the baseline and screen depth ratios in the incident
carrier chart stay fixed. The native startup uses the full lattice
spring. No smooth interpolating wall is an input.

`sharp_front_has_interface_term` proves a uniform obstruction to treating
the wall as a globally smooth sample. At the two neighboring cells on
opposite sides of the first front, the axial jump and both spring loads
cannot all tend to zero. This follows from the different on-site forces
of the material and vacuum and the same live axial balance. It explains
why the smooth-reference Core theorem cannot simply be applied across
the wall, without implying a fault in the equations.

`coarse_chi_from_core` applies Core's vector averaging bound to the
transverse detector component. `coarse_area_correlations` uses Core's
block product identity to retain both within-block correlations. The
periodic bond identity moves the C19 spring onto a smooth test without
requiring smoothness of the actual field. Moving the reciprocal area term
in the same way yields a test multiplied by the live Ψ field, so the
interface contribution remains in `weak_signal_force`.

The raw exit line, both aperture patches, and the screen are sampled
from the same exact history. The translation phase then gives the
Young factor in `raw_power_from_aperture_limits` if the propagation
discrepancy, phase-weighted aperture mismatch, and outside contribution
tend to zero and the aperture envelope has a limit. These are independent
proof obligations about the observed field. The finite-range bound
`finite_screen_power_error` keeps the propagation discrepancy explicit
for a screen at fixed distance. Mesh refinement by itself does not take
the far-field limit. The missing closure is the native interface-to-screen
propagation estimate on the growing number of updates, including the
finite-distance term, and limits of the two weighted exit errors. No
8,400-bit flight assumption appears in this route.

## Exact exit-to-screen representation

The step-one gate is an identity for the existing single-packet
both-open history at every refinement. It must reproduce the raw complex
screen reading with the actual C19 spring bonds across the exterior
boundary, the local matter and restoring-well loads, and the reciprocal
area load. Every input to the representation must come from that one
history. No matched shot, prescribed outgoing data, free-exterior
assumption or fitted optical phase may discharge the gate.

At owner revision `06c2c68`, the closest local results are
`SlitRetardedSource.exact_reconstruction` and
`SlitLateForces.exact_screen_forces`. They use real component loads
from a different launch and a sealed-run subtraction.
`FixedScaleWall.flight_is_native`, `no_outgoing_seed` and
`FixedScaleScreen.coarseRecord` are the complex same-wall providers
for this step. The pinned C19Core remains
`c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`. The exact complex force
already appears in `LayeredFlightBudget.exact_force_step`. The missing
handoff is the raw boundary-driven exterior representation on the
increasing number of samples. The default and registered workspace
discovery checks were run. Cached local search found matched
boundary-flux and optical controls, with distinct observables and
assumptions. Public refresh could not resolve GitHub DNS.

Restrict the existing signal after depth 71 in the incident carrier
chart. The response operator uses the same V3.7 spring on the
restricted field. Every link crossing the cut gives its actual
neighbor value as a boundary drive, including any crossing at the
periodic seam. The matter, restoring and area forces are evaluated
on the complete evolving complex fields before restriction. The
initial exterior signal is zero by the original upstream seed
theorem. Causal propagation of these four drives gives the
coherent measured screen, before power is taken.

Let `P` be the exterior indicator and `L` the positive projected
C19 bond load. In `ExteriorScreen` the stored exterior observable is
`u = P v`, where `v` is the transverse χ component of the original
history. Its centered update uses its own two preceding layers and
the following exact acceleration:

```text
-2 P L(u)
+ 2 P(x) sum_neigh w_xy (1-P(y)) v(y)
- P rhoPsi v
- P well(rhoChi) v
+ P (2/361) conj(Psi_axial) L(W)
```

The weights are the projected native C19 weights. The cut term has
support only on crossing bonds. For the periodic tile it includes the
seam. The exterior's two starting layers are zero. The response is a
finite sum of the past four sources propagated by powers of the exact
centered spring update. Each source uses the actual live fields at
that layer. In particular the area force retains the product of Ψ and
the full area load before averaging.

`raw_screen_from_live_forces` applies the same complex receiver
weights to these contributions before taking the power in
`raw_power_from_live_forces`. The footprint and time window are the
centered ones from the numerical fixed-scale probe. The detector
is 100 carrier-chart units from the last layer center, or 100/9
incident wavelengths at every resolution. `cuts_agree` proves
that choosing the exit at 71 or 75 gives the same total screen
amplitude. A cut at either depth still uses the interaction terms
in its exterior. This identity explains what a propagation limit
has to control. It supplies the exact interface-to-screen formula
and does not yet establish existence or values of the continuum
source limits.

`raw_limit_retains_each_contribution` records the continuum handoff
without assigning any surviving term a zero value. If the individual
complex source contributions have limits, the screen power tends
to the power of their coherent sum. The locked action and existing
axial preparation remain the inputs throughout.

```text
python -B experiments/layered_fixed_scale_probe.py --scale 1
python -B experiments/layered_fixed_scale_probe.py --scale 2
python -B experiments/layered_fixed_scale_probe.py --scale 1 --density-preserving-launch
python -B experiments/layered_fixed_scale_probe.py --scale 1 --exit-probe
python -B experiments/layered_fixed_scale_probe.py --scale 1 --transfer-probe
python -B experiments/layered_fixed_scale_probe.py --scale 1 --broadband-probe
```

The transfer diagnostic propagates the entire complex exit tone with the
free outgoing C19 dispersion at the incident frequency, including
evanescent Fourier components. It inserts no aperture amplitudes,
equates no left/right traces, and retains the finite propagation distance.
At the original resolution the depth-71 exit reconstruction gave 1.729%
at offset 19 versus 1.773% in the native screen, with a profile power RMS
discrepancy of 0.02156. The depth-75 reconstruction gave 1.642% with RMS
0.02349. This tests a propagation candidate. It does not bound exterior
backscatter, residual nonlinear forcing, or the carrier-window error.
At twice the resolution the same reconstructions gave 1.435% and 1.327%
versus 1.136% in the native screen, with profile RMS discrepancies of
0.02519 and 0.02577. The tested one-frequency reconstruction error did
not fall with refinement.

The broadband check propagated the complete recorded exit history with
zero time padding, then applied the same native screen window. It
predicted 1.803% at offset 19, versus 1.773% in the native history,
with RMS 0.02305. Resolving the carrier bandwidth preserved the fringe
but did not remove the profile discrepancy. A proof must still account
for the departure from a free outgoing exterior and the finite detector.
