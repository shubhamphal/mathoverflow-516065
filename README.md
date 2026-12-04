# MathOverflow 516065: Rotationally Averaged Center of Gravity of Spray-Painted Convex Bodies

This repository provides a complete, self-contained Lean 4 and Mathlib formalization (together
with an accompanying 20-page paper at `paper/mathoverflow_516065.pdf`) resolving
[MathOverflow question 516065](https://mathoverflow.net/questions/516065), *"Does uniform
\"spray paint\" on a convex body shift its rotationally averaged center of gravity?"*, posed by
Peter El Ghazal on October 15, 2026 (cross-posted on September 13, 2026 as
[Mathematics Stack Exchange question 5149300](https://math.stackexchange.com/questions/5149300)).

## Mathematical Summary

Let $K \subset \mathbb{R}^3$ be a compact convex body carrying an integrable nonnegative mass
density $\rho_K$ of positive mass $M_K$ and center of mass $C_{MK}$. Uniformly coating
$\partial K$ to thickness $r > 0$ with paint of constant density $\rho_p > 0$ forms the parallel
convex body $G = K \cup ((\partial K \oplus B_r) \setminus K) = K \oplus B_r$ with combined
density $\rho_G$, total mass $M_G > M_K$, and center of mass $C_{MG}$. Placed in the exterior
Newtonian gravitational field $\mathbf{g}(x) = -(G_N M_{\mathrm{ext}}/\|x - r_0\|^3)(x - r_0)$ of
a point mass at $r_0 \in \mathbb{R}^3$ with $D = \|C_{MK} - r_0\| > \sup_{x \in G} \|x - C_{MK}\|$,
each orientation $g \in \mathrm{SO}(3)$ of $G$ about $C_{MK}$ determines a unique effective center
of gravity $\mathbf{C}_G(g) \in \mathbb{R}^3 \setminus \{r_0\}$ with
$\mathbf{F}_G(g) = M_G \mathbf{g}(\mathbf{C}_G(g))$. Writing $\mu$ for normalized $\mathrm{SO}(3)$
Haar measure, $\langle \mathbf{C}_G \rangle = \int_{\mathrm{SO}(3)} \mathbf{C}_G(g)\,d\mu(g)$, and
$\mathbf{e} = D^{-1}(C_{MK} - r_0)$, we resolve the question in the negative and determine the
exact displacement from both $C_{MK}$ and $C_{MG}$:

1. **Force averaging vs. position averaging and universal quadrupole-dipole law.** Although
   $\int_{\mathrm{SO}(3)} \mathbf{F}_\rho(g; c, r_0)\,d\mu(g) = M \mathbf{g}(c)$ holds identically
   for every pivot $c$, the position average shifts purely radially and independently of
   $G_N M_{\mathrm{ext}}$, satisfying
   $\lim_{D \to \infty} D^3(\langle \mathbf{C}_\rho \rangle_{c, r_0} - c) = c_3(\rho, c)\mathbf{e}$
   with

   $$c_3(\rho, c) = \frac{9}{32}\|p\|^4 - \frac{9}{20}\|Q_c\|_F^2 + \frac{3}{4} p^{\mathsf{T}} Q_c p,$$

   where $p = C_M - c$ is the dipole shift and $Q_c$ is the mass-normalized central traceless
   quadrupole tensor, with explicit $O(D^{-4})$ error bound.
2. **Central attraction and sharp $3/32$ repulsion threshold.** About $c = C_M$ ($p = 0$),
   $c_3(\rho, C_M) = -(9/20)\|Q_c\|_F^2 \le 0$, strictly negative whenever $Q_c \ne 0$. For an
   offset pivot, $c_3(\rho, c) < 0$ holds whenever $Q_c \ne 0$ and
   $\|p\|^4 \le \frac{3}{32}\|Q_c\|_F^2$, while $c_3(\rho, c) > 0$ can occur for every ratio above
   $3/32$. This also gives the displacement from $C_{MG}$ via
   $\langle \mathbf{C}_G \rangle - C_{MG} = (C_{MK} - C_{MG}) + c_3(\rho_G, C_{MK}) D^{-3}\mathbf{e} + O(D^{-4})$.
3. **Eccentric-core painted-ball phase transition at $\lambda_* = 3/7$ and zero exceptions.** For a
   ball $K = B(a_0, R_0)$ whose unpainted density is spherically symmetric about an offset center
   $c_0 = C_{MK}$ ($a = \|a_0 - c_0\| > 0$), $\mathbf{C}_K(g) = \langle \mathbf{C}_K \rangle = C_{MK}$
   before painting, whereas after painting with mass fraction $\lambda = M_p/(M_K + M_p) \in (0, 1)$,
   $c_3(\rho_G, c_0) = \frac{3}{40}\lambda^2(1 - \lambda)(7\lambda - 3) a^4$. Thin coats
   ($\lambda < 3/7$, $0 < r < r_*$) shift $\langle \mathbf{C}_G \rangle$ toward $r_0$, thick coats
   ($\lambda > 3/7$, $r > r_*$) shift $\langle \mathbf{C}_G \rangle$ away from $r_0$, and at the
   critical coat $\lambda = 3/7$ ($r = r_*$, $(R_0 + r_*)^3 = R_0^3 + 9 M_K/(16\pi\rho_p)$) the
   fifth-order coefficient is strictly positive, $c_5(3/7) = \frac{108}{12005} a^6 > 0$, leaving
   zero exceptional pairs $(r, \rho_p)$. A concrete ball $K = B(e_0, 4)$ with density
   $\rho_K \ge 1$ everywhere on $K$ realizes all three regimes directly.
4. **Uniform painted hemisphere and Steiner-point drift.** For the uniform upper unit hemisphere
   $K_{\mathrm{hemi}}$ coated at matching density $\rho_p = \rho_0 > 0$, $C_{MG}(r)$ drifts
   monotonically from $(3/8)e_2$ to the Steiner point $s(K_{\mathrm{hemi}}) = (1/4)e_2$, while
   $c_3(\rho_{G_r}, C_{MK}) < -729/163840 = c_3(\rho_K, C_{MK}) < 0$ for every $r > 0$ and
   $c_3(\rho_{G_r}, C_{MK})/r^2 \to -81\pi^2/163840$ as $r \to \infty$.

## Key Declarations in `Mathoverflow516065.lean`

All public declarations live in namespace `Mathoverflow516065` and import only
`Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls`.

### Public Specification (`#L40`--`#L181`)

- Euclidean geometry, `SO(3)`, and parallel bodies: `Vec3` ([`#L40`](Mathoverflow516065.lean#L40)),
  `SO3` ([`#L43`](Mathoverflow516065.lean#L43)), `rotVec` ([`#L46`](Mathoverflow516065.lean#L46)),
  `minkowskiSum` ([`#L50`](Mathoverflow516065.lean#L50)), `paintBody` ([`#L54`](Mathoverflow516065.lean#L54)),
  `paintDensity` ([`#L58`](Mathoverflow516065.lean#L58)), `totalMass` ([`#L63`](Mathoverflow516065.lean#L63)),
  `centerOfMass` ([`#L67`](Mathoverflow516065.lean#L67)), `setCentroid` ([`#L71`](Mathoverflow516065.lean#L71)).
- Newtonian field, force, and Haar-averaged center of gravity:
  `newtonField` ([`#L76`](Mathoverflow516065.lean#L76)),
  `newtonFieldInv` ([`#L80`](Mathoverflow516065.lean#L80)),
  `rotatedDensity` ([`#L84`](Mathoverflow516065.lean#L84)),
  `rotatedForce` ([`#L88`](Mathoverflow516065.lean#L88)),
  `IsEffCenterOfGravity` ([`#L93`](Mathoverflow516065.lean#L93)),
  `effCenterOfGravity` ([`#L99`](Mathoverflow516065.lean#L99)),
  `avgCenterOfGravity` ([`#L104`](Mathoverflow516065.lean#L104)),
  `outwardUnit` ([`#L110`](Mathoverflow516065.lean#L110)),
  `radialShift` ([`#L114`](Mathoverflow516065.lean#L114)).
- Multipole invariants and explicit witness parameters:
  `quadrupoleTensor` ([`#L120`](Mathoverflow516065.lean#L120)),
  `centralQuadrupole` ([`#L128`](Mathoverflow516065.lean#L128)),
  `frobNormSq` ([`#L132`](Mathoverflow516065.lean#L132)),
  `quadForm` ([`#L136`](Mathoverflow516065.lean#L136)),
  `quadrupoleDipoleCoeff` ([`#L141`](Mathoverflow516065.lean#L141)),
  `paintedBallC3` ([`#L146`](Mathoverflow516065.lean#L146)),
  `paintedBallC5` ([`#L151`](Mathoverflow516065.lean#L151)),
  `supportFun` ([`#L156`](Mathoverflow516065.lean#L156)),
  `steinerPoint` ([`#L160`](Mathoverflow516065.lean#L160)),
  `unitHemisphere` ([`#L167`](Mathoverflow516065.lean#L167)),
  `hemiVolPoly` ([`#L172`](Mathoverflow516065.lean#L172)),
  `hemiMomPoly` ([`#L177`](Mathoverflow516065.lean#L177)),
  `hemiQuadParam` ([`#L181`](Mathoverflow516065.lean#L181)).

### Exported Theorems

| Declaration | Location | Paper | Statement |
| --- | --- | --- | --- |
| `parallel_body_and_centroid_shift` | [`#L548`](Mathoverflow516065.lean#L548) | Theorem 2.1 | `paintBody K r = K + B_r`, compactness, convexity, nonempty interior, coat mass, and centroid lever law |
| `so3_haar_moments_and_newton_shell` | [`#L1809`](Mathoverflow516065.lean#L1809) | Theorem 2.2 | Normalized `SO(3)` Haar radial law, degree-2/3/4 isotropic moments, and Newton's shell theorem |
| `eff_cog_wellposed_force_avg_and_radial` | [`#L2290`](Mathoverflow516065.lean#L2290) | Theorem 2.3 | Unique effective center of gravity, exact Haar force-average invariance, and coupling-independent radial shift |
| `universal_quadrupole_dipole_asymptotic` | [`#L4573`](Mathoverflow516065.lean#L4573) | Theorem 3.1 | Universal quadrupole-dipole asymptotic with explicit $O(D^{-4})$ bound and parallel-axis decomposition |
| `central_attraction_and_sharp_repulsion_threshold` | [`#L4749`](Mathoverflow516065.lean#L4749) | Theorem 4.1 | Universal central attraction iff $Q_c \ne 0$ and sharp $3/32$ dipole-quadrupole repulsion threshold |
| `eccentric_painted_ball_phase_transition` | [`#L6140`](Mathoverflow516065.lean#L6140) | Theorem 5.1 | Eccentric painted-ball $3/7$ phase transition, critical repulsion $c_5(3/7) = 108/12005 > 0$, and zero exceptions |
| `uniform_painted_hemisphere_and_steiner_limit` | [`#L7314`](Mathoverflow516065.lean#L7314) | Theorem 6.1 | Uniform painted hemisphere Steiner polynomials, Steiner-point limit $(1/4)e_2$, and strict inward shift |
| `mathoverflow_516065` | [`#L7727`](Mathoverflow516065.lean#L7727) | Theorem 7.1 | Complete negative resolution for strictly positive density $\rho_K \ge 1$ on $K$ and uniform matching density |

Every exported theorem uses only the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`, with zero `sorry`, zero custom axioms, and zero `maxHeartbeats` overrides.

## Repository Layout

- `Mathoverflow516065.lean` -- standalone Lean 4 entry point (31 definitions, 8 exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- standalone specification and official
  Lean `comparator` configuration (`enable_nanoda: true`) across all 8 exported theorems.
- `paper/mathoverflow_516065.tex`, `paper/mathoverflow_516065.pdf` -- self-contained 20-page AMS
  paper aligned 1-to-1 with `Mathoverflow516065.lean`.
- `formalization.yaml` -- Palomar Registry (`v0.4`) metadata manifest
  (<https://submit.palomar-registry.org/>).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/` -- pinned
  `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/`, `test/`, `.github/` -- source hygiene, manifest validator, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

To verify kernel-level conformance with [`comparator`](https://github.com/leanprover/comparator):

```bash
lake env comparator comparator.json
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache
License, Version 2.0 (`LICENSE`).
