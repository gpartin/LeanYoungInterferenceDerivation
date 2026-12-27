# Young interference proof design

1. Use the exact centered C19Core V3.7 update with both fields governed by
   the action. Prepare zero matter and a homogeneous χ reference of norm 19.
   Give the transverse optical signal two periodic initial layers.
2. Differentiate the exact χ history in the launch amplitude at zero.
   Prove that the fifth-power well has zero first derivative on this reference
   and that the full C19 spring survives. Show additivity and translation
   covariance of this tangent.
3. Use a directional Fourier receiver built by summing the same χ history
   against a periodic character. Derive its source phase by translating the
   summation. Compare two equal coherent launches, a single launch, and
   a phase-reversed second launch.
4. Match the receiver's baseline wavevector component to angle and wavelength,
   then prove the bright and dark positions. Bound the claim to the measured
   directional channel and the weak-launch limit at each fixed layer.

## Preflight

The completion gate is an end-to-end native-history theorem, not an algebraic
interference calculation alone. The phase shift must follow from source
translation; no imposed fringe spacing, frozen χ, slit boundary or independent
optical equation may stand in for this step. Periodic preparation, homogeneity,
common polarization and small launch amplitude delimit the result. A local
screen, live material apertures, an occupied matter background and a uniform
in-time or physical-refinement limit are additional claims.

- C19Core c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7,
  LeanEinstein.Stage1.InfiniteDynamics.next_step and free. Import the update
  and compile a direct application to the prepared history.
- Stage1Native.scalarC19Laplacian_equivariant from that pin establishes
  spatial covariance in the native stencil. The periodic receiver needs
  finite reindexing and a scalar projected tangent, which its statement
  does not supply.
- LeanMaxwellDerivation 09666f7158464a48744995223f975a528ea52dc8,
  Response.response and Radiation.every_wavevector cover a projected driven
  χ equation and continuum wavevector modes. Neither gives two translated
  launches in one exact history or this receiver. The nested packet provider
  also distinguishes exact nonlinear compatibility from linear superposition.
  Use Core directly to avoid importing a separate optical preparation.

- The public discovery snapshot also reports Maxwell's
  `LeanEinstein.Wave.spatial_balance` at
  `2aca893f9810c93e8a3b5e609ea8cea271ed6d7a`. That identity applies to an
  individual prepared carrier on the infinite lattice. The receiver
  recurrence here applies to the Fourier coefficient of arbitrary periodic
  real χ tangent layers and is derived from the same Core difference operator.

## Canonical source lock

Paper 45 v40.5 / FlatV37 starts with complex triplets and has $B=1$,
$\kappa=19$, and reference norm $\chi_0=19$. With positive difference
operator $L f_i=\sum_v w_v(f_i-f_{i+v})$, the proof uses the exact invariant
real slice $\Psi=0$. Its centered update is

$$
\chi^{n+1}_i = 2\chi^n_i-\chi^{n-1}_i -
 h^2\left[
  \frac{3(\|\chi^n_i\|^2-19^2)^5}{19^8}\chi^n_i + 2 L\chi^n_i
 \right].
$$

The native update is imported and equality with this restriction is proved.
Face weights are 2, edge weights are 1, and the interaction through the
exterior area vanishes on this slice because Ψ remains zero.

SHA-256 source lock
- framework_lock_v40_5.json `aa0c54a4adb7a4cc34732a7f4ed6f0c84dc24c1792cdfc629b66cb1da963bc76`
- LFM_CURRENT_FRAMEWORK_V40_5.md `57b5efb0c7a2121d3c7c0f8bdf1db5f8d5d82b0e47b166c90dded42c4a61cb33`
