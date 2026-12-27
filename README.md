# Lean Young Interference Derivation

This Lean project derives Young's bright and dark angular fringe laws in a
directional Fourier receiver on the exact centered C19 V3.7 evolution, in the
weak-launch limit. Two equal prepared optical profiles are translated copies.
The preparation combines them before evolution, and the receiver reads the
transverse component of the resulting single χ history.

For spacing $d$, wavelength $\lambda$, and direction $\theta$, the weak
two-source intensity in a selected channel, relative to its single-source
intensity $I_1$, is

$$
I_+ = 4 I_1 \cos^2\!\left(\pi d\sin\theta / \lambda\right).
$$

The bright orders have $d\sin\theta=m\lambda$, and the dark orders have
$d\sin\theta=(m+\tfrac12)\lambda$, for accessible integer orders $m$.
Changing the sign of the second source gives the complementary sine-squared
law. These formulas compare the two-source and single-source intensities
in the same channel, so they allow a direction-dependent source envelope.

## Proof chain

1. [Native](LeanYoungInterferenceDerivation/Native.lean) embeds a real,
   three-dimensional periodic preparation in the complex two-field action,
   proves it runs the exact synchronous step, and differentiates the resulting
   history at zero launch amplitude for every fixed layer. The spring remains
   and the flat well has zero first derivative on the prepared reference.
2. [Receiver](LeanYoungInterferenceDerivation/Receiver.lean) proves the
   translation rule by reindexing the detector sum and derives the normalized
   bright, dark and phase-reversed intensities.
3. [Experiment](LeanYoungInterferenceDerivation/Experiment.lean) constructs the
   receiver from the three-dimensional periodic Fourier characters and proves
   weak-launch limits for the exact history. The relative source phase comes
   from the physical displacement expressed in lattice coordinates.
4. [Geometry](LeanYoungInterferenceDerivation/Geometry.lean) converts the
   phase to the projected baseline in wavelength units. For a physical
   direction interpretation, use the resolved wavevector representative
   within the lattice's first Brillouin zone.
5. [Propagation](LeanYoungInterferenceDerivation/Propagation.lean) gives the
   directional coefficient's actual C19 time recurrence and a nonzero
   point-source control after one update.

The exact preparation uses a norm-19 homogeneous χ reference and an invariant
zero-Ψ slice, with the transverse disturbance supplying the launched signal.
No component of χ is frozen. The intensity is the squared modulus of the
reference-subtracted directional amplitude divided by launch strength squared.
It is a channel coefficient. A local screen, freely evolved material slits,
an occupied matter background, and a limit uniform in propagation time remain
open in this proof. The common pitch in the geometry cancels from the angle
law, so the result needs no absolute length calibration.

## Verify

Run `python verify.py` with the pinned Lean toolchain in a standalone
checkout, or `python -X utf8 c19.py verify LeanYoungInterferenceDerivation`
from a registered C19Workspace checkout. The project uses C19Core
[c4cc12f](https://github.com/gpartin/C19Core/tree/c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7).
The checker builds the complete proof and audits the main declarations.

The reference textbook form is
[OpenStax, Young's Double-Slit Experiment](https://openstax.org/books/college-physics/pages/27-3-youngs-double-slit-experiment).
See [the proof design](DESIGN.md) for provider selection and claim gates.

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)
