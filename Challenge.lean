module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

namespace Mathoverflow516065

/-- Euclidean 3-space `R^3` with the standard `L^2` inner product, norm, and Lebesgue measure. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The 3D special orthogonal group `SO(3)` of real `3 x 3` orthogonal matrices of det `1`. -/
abbrev SO3 : Type := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)

/-- Orthogonal action `g * v` of a rotation `g : SO(3)` on a vector `v : R^3`. -/
noncomputable def rotVec (g : SO3) (v : Vec3) : Vec3 :=
  Matrix.toEuclideanLin (g : Matrix (Fin 3) (Fin 3) ℝ) v

/-- Pointwise Minkowski sum `{x | exists y in A, exists z in B, x = y + z}` in `R^3`. -/
def minkowskiSum (A B : Set Vec3) : Set Vec3 :=
  {x : Vec3 | ∃ y ∈ A, ∃ z ∈ B, x = y + z}

/-- Spray-painted body `G = K cup ((frontier K + B_r) \ K)` of uniform coat thickness `r`. -/
def paintBody (K : Set Vec3) (r : ℝ) : Set Vec3 :=
  K ∪ (minkowskiSum (frontier K) (Metric.closedBall (0 : Vec3) r) \ K)

/-- Combined density of a substrate `(K, rhoK)` with uniform paint density `rhop` on `G \ K`. -/
noncomputable def paintDensity (K : Set Vec3) (r : ℝ) (rhoK : Vec3 → ℝ) (rhop : ℝ)
    (x : Vec3) : ℝ :=
  Set.indicator K rhoK x + Set.indicator (paintBody K r \ K) (fun _ => rhop) x

/-- Total mass `M = int_{R^3} rho(x) dx` of a density `rho` on `R^3`. -/
noncomputable def totalMass (rho : Vec3 → ℝ) : ℝ :=
  ∫ x : Vec3, rho x

/-- Center of mass `C_M = M^(-1) int_{R^3} rho(x) x dx` of a density `rho` on `R^3`. -/
noncomputable def centerOfMass (rho : Vec3 → ℝ) : Vec3 :=
  (totalMass rho)⁻¹ • ∫ x : Vec3, rho x • x

/-- Geometric centroid `vol(S)^(-1) int_S x dx` of a measurable region `S` in `R^3`. -/
noncomputable def setCentroid (S : Set Vec3) : Vec3 :=
  (MeasureTheory.volume.real S)⁻¹ • ∫ x in S, x

/-- External point-mass Newtonian gravitational field
`g(x) = -(G_N M_ext / ||x - r0||^3) (x - r0)`. -/
noncomputable def newtonField (gConst mExt : ℝ) (r0 x : Vec3) : Vec3 :=
  -(gConst * mExt / ‖x - r0‖ ^ 3) • (x - r0)

/-- Explicit inverse `g^(-1)(w) = r0 - sqrt(G_N M_ext) ||w||^(-3/2) w` of `newtonField`. -/
noncomputable def newtonFieldInv (gConst mExt : ℝ) (r0 w : Vec3) : Vec3 :=
  r0 - (Real.sqrt (gConst * mExt) / (‖w‖ * Real.sqrt ‖w‖)) • w

/-- Density profile `x |-> rho(g^(-1)(x - c) + c)` obtained by rotating `rho` by `g` about `c`. -/
noncomputable def rotatedDensity (rho : Vec3 → ℝ) (c : Vec3) (g : SO3) (x : Vec3) : ℝ :=
  rho (rotVec g⁻¹ (x - c) + c)

/-- Total Newtonian gravitational force `F(g) = int_{R^3} rho^(g)(x) g(x) dx` under rotation `g`. -/
noncomputable def rotatedForce (rho : Vec3 → ℝ) (gConst mExt : ℝ) (r0 c : Vec3)
    (g : SO3) : Vec3 :=
  ∫ x : Vec3, rotatedDensity rho c g x • newtonField gConst mExt r0 x

/-- Predicate `cg != r0 and F(g) = M g(cg)` defining the effective center of gravity under `g`. -/
def IsEffCenterOfGravity (rho : Vec3 → ℝ) (gConst mExt : ℝ) (r0 c : Vec3)
    (g : SO3) (cg : Vec3) : Prop :=
  cg ≠ r0 ∧
    rotatedForce rho gConst mExt r0 c g = totalMass rho • newtonField gConst mExt r0 cg

/-- Effective center of gravity `C(g) = g^(-1)(M^(-1) F(g))` under `g : SO(3)` about `c`. -/
noncomputable def effCenterOfGravity (rho : Vec3 → ℝ) (gConst mExt : ℝ) (r0 c : Vec3)
    (g : SO3) : Vec3 :=
  newtonFieldInv gConst mExt r0 ((totalMass rho)⁻¹ • rotatedForce rho gConst mExt r0 c g)

/-- Rotationally averaged effective center of gravity `<C> = int_{SO(3)} C(g) d mu(g)`. -/
noncomputable def avgCenterOfGravity [MeasurableSpace SO3]
    (rho : Vec3 → ℝ) (gConst mExt : ℝ) (r0 c : Vec3)
    (mu : MeasureTheory.Measure SO3) : Vec3 :=
  ∫ g : SO3, effCenterOfGravity rho gConst mExt r0 c g ∂mu

/-- Outward radial unit vector `e = ||c - r0||^(-1) (c - r0)` pointing from source `r0` to `c`. -/
noncomputable def outwardUnit (c r0 : Vec3) : Vec3 :=
  ‖c - r0‖⁻¹ • (c - r0)

/-- Signed radial displacement `Delta = <<C> - c, e>` along the outward direction `outwardUnit`. -/
noncomputable def radialShift [MeasurableSpace SO3] (rho : Vec3 → ℝ) (c r0 : Vec3)
    (mu : MeasureTheory.Measure SO3) : ℝ :=
  @inner ℝ Vec3 _ (avgCenterOfGravity rho 1 1 r0 c mu - c) (outwardUnit c r0)

/-- Mass-normalized traceless quadrupole `Q_{ij} = M^(-1) int (3 z_i z_j - ||z||^2 d_{ij}) rho`
about an arbitrary reference point `ref : R^3` (`z = x - ref`). -/
noncomputable def quadrupoleTensor (rho : Vec3 → ℝ) (ref : Vec3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    (totalMass rho)⁻¹ *
      ∫ x : Vec3,
        rho x * (3 * (x - ref) i * (x - ref) j - if i = j then ‖x - ref‖ ^ 2 else 0)

/-- Central traceless quadrupole tensor `Q_c` taken about the body's own center of mass `C_M`. -/
noncomputable def centralQuadrupole (rho : Vec3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  quadrupoleTensor rho (centerOfMass rho)

/-- Squared Frobenius norm `||Q||_F^2 = sum_{i, j} Q_{ij}^2` of a real `3 x 3` matrix. -/
def frobNormSq (Q : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, Q i j ^ 2

/-- Quadratic form `p^T Q p = sum_{i, j} p_i Q_{ij} p_j` of a `3 x 3` matrix on `p : R^3`. -/
def quadForm (Q : Matrix (Fin 3) (Fin 3) ℝ) (p : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, p i * Q i j * p j

/-- Universal leading `O(D^(-3))` radial shift coefficient
`c_3(rho, c) = -(3/80) ||Q_c||_F^2 + (3/20) p^T Q_c p` with `p = C_M(rho) - c`. -/
noncomputable def quadrupoleDipoleCoeff (rho : Vec3 → ℝ) (c : Vec3) : ℝ :=
  -(3 / 80 : ℝ) * frobNormSq (centralQuadrupole rho) +
    (3 / 20 : ℝ) * quadForm (centralQuadrupole rho) (centerOfMass rho - c)

/-- Leading `O(D^(-3))` factor `(3/40) lambda^2 (1 - lambda) (7 lambda - 3)` for a painted ball. -/
noncomputable def paintedBallC3 (lam : ℝ) : ℝ :=
  (3 / 40 : ℝ) * lam ^ 2 * (1 - lam) * (7 * lam - 3)

/-- Next-order `O(D^(-5))` factor
`(1/280) lambda^2 (1 - lambda) (539 lambda^3 - 1162 lambda^2 + 735 lambda - 120)`. -/
noncomputable def paintedBallC5 (lam : ℝ) : ℝ :=
  (1 / 280 : ℝ) * lam ^ 2 * (1 - lam) *
    (539 * lam ^ 3 - 1162 * lam ^ 2 + 735 * lam - 120)

/-- Support function `h_K(u) = sup_{x in K} <x, u>` of a set `K` in `R^3`. -/
noncomputable def supportFun (K : Set Vec3) (u : Vec3) : ℝ :=
  sSup ((fun x : Vec3 => @inner ℝ Vec3 _ x u) '' K)

/-- Steiner point `s(K) = 3 int_{SO(3)} h_K(g e_2) (g e_2) d mu(g)` of a convex body in `R^3`. -/
noncomputable def steinerPoint [MeasurableSpace SO3] (K : Set Vec3)
    (mu : MeasureTheory.Measure SO3) : Vec3 :=
  (3 : ℝ) • ∫ g : SO3,
    supportFun K (rotVec g (EuclideanSpace.single 2 1)) •
      rotVec g (EuclideanSpace.single 2 1) ∂mu

/-- Closed upper unit hemisphere `{x in closedBall 0 1 | 0 <= x_2}` in `R^3`. -/
def unitHemisphere : Set Vec3 :=
  {x : Vec3 | x ∈ Metric.closedBall (0 : Vec3) 1 ∧ 0 ≤ x 2}

/-- Reduced Steiner volume polynomial `2/3 + 3 r + (2 + pi/2) r^2 + (4/3) r^3` of
`paintBody unitHemisphere r` (divided by `pi`). -/
noncomputable def hemiVolPoly (r : ℝ) : ℝ :=
  2 / 3 + 3 * r + (2 + Real.pi / 2) * r ^ 2 + 4 / 3 * r ^ 3

/-- Reduced Steiner `x_2`-moment polynomial `1/4 + r + r^2 + (1/3) r^3` of
`paintBody unitHemisphere r` (divided by `pi`). -/
noncomputable def hemiMomPoly (r : ℝ) : ℝ :=
  1 / 4 + r + r ^ 2 + 1 / 3 * r ^ 3

/-- Axial central quadrupole parameter `q_c(r)` of the uniform parallel unit hemisphere `G_r`. -/
noncomputable def hemiQuadParam (r : ℝ) : ℝ :=
  -(r / 4 + Real.pi / 4 * r ^ 2 + 2 / 3 * r ^ 3 + Real.pi / 16 * r ^ 4) / hemiVolPoly r -
    (hemiMomPoly r / hemiVolPoly r) ^ 2

section

open MeasureTheory
open EuclideanSpace (single)
open PiLp (add_apply sub_apply smul_apply neg_apply single_apply zero_apply norm_single)
open ENNReal (toReal_ofReal toReal_mul toReal_pow ofReal_pos)
open intervalIntegral (integral_eq_sub_of_hasDerivAt integral_mono_on integral_of_le
  integral_comp_mul_right integral_comp_sub_right)
open Metric (closedBall ball sphere mem_closedBall mem_ball mem_sphere mem_closedBall_self
  mem_ball_self closedBall_subset_closedBall ball_subset_closedBall closedBall_zero
  isClosed_closedBall isOpen_ball isCompact_iff_isClosed_bounded)
open Filter (Tendsto atTop Eventually eventually_atTop)
open Set (indicator indicator_of_mem indicator_of_notMem indicator_nonneg indicator_apply
  Icc Ioc Ioo Ioi Ici uIcc uIcc_of_le uIoc_of_le mem_Icc mem_Ioc mem_Ioo mem_Ioi
  mem_singleton_iff mem_sdiff mem_union mem_inter_iff sdiff_subset inter_eq_left
  inter_sdiff_assoc sdiff_union_of_subset disjoint_sdiff_left disjoint_left Ioc_subset_Icc_self
  Icc_subset_Icc_left Icc_subset_Icc_right Ioc_union_Ioc_eq_Ioc univ mem_image)
open Real (pi pi_pos pi_ne_zero sqrt sq_sqrt sqrt_sq sqrt_nonneg sqrt_pos sqrt_le_sqrt
  sqrt_lt_sqrt sqrt_one sqrt_mul sqrt_div sqrt_zero sqrt_eq_zero' sqrt_sq_eq_abs sin cos
  sin_sq_add_cos_sq sin_zero cos_zero sin_pi_div_two cos_pi_div_two sin_pi cos_pi
  hasDerivAt_sin hasDerivAt_cos continuous_sin continuous_cos cos_nonneg_of_mem_Icc
  rpow_natCast rpow_mul volume_Icc volume_real_Ioo volume_real_Icc_of_le norm_eq_abs dist_eq)
open Matrix (cons_val_zero cons_val_one cons_val diagonal diagonal_apply_eq diagonal_apply_ne
  toEuclideanLin specialOrthogonalGroup det_fin_three mul_apply transpose_apply one_apply)
open Finset (sum_congr sum_nonneg sum_mul mul_sum mem_univ sum_ite_eq' sum_add_distrib
  sum_sub_distrib sum_const_zero)
open Fin (sum_univ_three isValue reduceEq val_zero val_one val_two)
open Function (comp_def uncurry)

/-- **Theorem 1 (Parallel-Body Identity, Mass Additivity, and Paint-Shell Centroid Shift).**
For every nonempty compact set `K` in `R^3` and coat thickness `r > 0`, the spray-painted body
`G = paintBody K r` coincides with the Minkowski parallel body `K + closedBall 0 r` and the
`r`-sublevel set `{x | infDist x K <= r}`, is compact (and convex if `K` is convex) with
nonempty interior, and has strictly positive finite shell volume `vol(G \ K)`. For any
nonnegative integrable substrate density `rhoK` supported on `K` of positive mass `M_K` and any
uniform paint density `rhop > 0`, `rhoG = paintDensity K r rhoK rhop` is nonnegative and
integrable with mass `M = M_K + rhop * vol(G \ K) > M_K`, and its center of mass shifts by
`C_{MG} - C_{MK} = lambda * (setCentroid (G \ K) - C_{MK})` with paint mass fraction
`lambda = rhop * vol(G \ K) / M in (0, 1)`; in particular `C_{MG} = C_{MK}` iff the paint-shell
centroid coincides with `C_{MK}`. -/
theorem parallel_body_and_centroid_shift (K : Set Vec3) (rhoK : Vec3 → ℝ) (r rhop : ℝ)
    (hK : IsCompact K) (hne : K.Nonempty) (hr : 0 < r)
    (hint : Integrable rhoK) (hnn : ∀ x, 0 ≤ rhoK x)
    (hsupp : ∀ x, x ∉ K → rhoK x = 0) (hmK : 0 < totalMass rhoK) (hrhop : 0 < rhop) :
    let G := paintBody K r; let rhoG := paintDensity K r rhoK rhop
    let vShell := volume.real (G \ K); let lam := rhop * vShell / totalMass rhoG
    G = minkowskiSum K (closedBall (0 : Vec3) r) ∧ G = {x : Vec3 | Metric.infDist x K ≤ r} ∧
      IsCompact G ∧
      (Convex ℝ K → Convex ℝ G) ∧
      (interior G).Nonempty ∧
      0 < vShell ∧
      Integrable rhoG ∧
      (∀ x, 0 ≤ rhoG x) ∧
      (∀ x, x ∉ G → rhoG x = 0) ∧
      totalMass rhoG = totalMass rhoK + rhop * vShell ∧
      0 < lam ∧ lam < 1 ∧
      centerOfMass rhoG - centerOfMass rhoK = lam • (setCentroid (G \ K) - centerOfMass rhoK) ∧
      (centerOfMass rhoG = centerOfMass rhoK ↔ setCentroid (G \ K) = centerOfMass rhoK) := by
  sorry

/-- **Theorem 2 (`SO(3)` Haar Probability Measure, Archimedes Law, Isotropic Moments, and
3D Newton Shell Theorem).**
There exists a unique normalized Haar probability measure on `SO(3)`, which is automatically
two-sided and inversion invariant. For every such measure `mu`: (i) for all unit vectors `v, e`
and continuous `phi : R -> R`, `int phi(<g v, e>) d mu = (1/2) int_{-1}^1 phi(t) dt`; (ii) the
first four isotropic orbital moments satisfy `int g v d mu = 0`,
`int <g v, a><g v, b> d mu = (1/3) ||v||^2 <a, b>`, `int <g v, a><g v, b><g v, c> d mu = 0`, and
`int <g v, a><g v, b><g v, c><g v, d> d mu = (||v||^4 / 15) (<a,b><c,d> + <a,c><b,d> + <a,d><b,c>)`;
(iii) the exterior and interior `SO(3)` orbit Newton shell theorem holds; and (iv) every uniform
spherical shell `closedBall a R2 \ closedBall a R1` (`0 <= R1 <= R2 < ||a - r0||`) exerts the
exact exterior Newtonian field of a point mass `(4/3) pi (R2^3 - R1^3)` at `a`. -/
theorem so3_haar_moments_and_newton_shell [MeasurableSpace SO3] [BorelSpace SO3] :
    (∃ mu : Measure SO3, mu.IsHaarMeasure ∧ IsProbabilityMeasure mu) ∧
    (∀ (mu nu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
      [nu.IsHaarMeasure] [IsProbabilityMeasure nu], mu = nu) ∧
    (∀ (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu],
      (∀ h : SO3, mu.map (fun g : SO3 => g * h) = mu) ∧
      mu.map (fun g : SO3 => g⁻¹) = mu ∧
      (∀ (v e : Vec3) (phi : ℝ → ℝ), ‖v‖ = 1 → ‖e‖ = 1 → Continuous phi →
        (∫ g : SO3, phi (inner ℝ (rotVec g v) e) ∂mu) =
          (1 / 2 : ℝ) * ∫ t in Icc (-1 : ℝ) 1, phi t) ∧
      (∀ v : Vec3, (∫ g : SO3, rotVec g v ∂mu) = 0) ∧
      (∀ v a b : Vec3, (∫ g : SO3, inner ℝ (rotVec g v) a * inner ℝ (rotVec g v) b ∂mu) =
          (1 / 3 : ℝ) * ‖v‖ ^ 2 * inner ℝ a b) ∧
      (∀ v a b c : Vec3, (∫ g : SO3, inner ℝ (rotVec g v) a * inner ℝ (rotVec g v) b *
            inner ℝ (rotVec g v) c ∂mu) = 0) ∧
      (∀ v a b c d : Vec3, (∫ g : SO3, inner ℝ (rotVec g v) a * inner ℝ (rotVec g v) b *
            inner ℝ (rotVec g v) c * inner ℝ (rotVec g v) d ∂mu) =
          (‖v‖ ^ 4 / 15) * ( inner ℝ a b * inner ℝ c d + inner ℝ a c * inner ℝ b d +
            inner ℝ a d * inner ℝ b c)) ∧
      (∀ (gConst mExt : ℝ) (r0 c y : Vec3), c ≠ r0 → ‖y‖ ≠ ‖c - r0‖ →
        (∫ g : SO3, newtonField gConst mExt r0 (c + rotVec g y) ∂mu) =
          if ‖y‖ < ‖c - r0‖ then newtonField gConst mExt r0 c else 0)) ∧
    (∀ (gConst mExt : ℝ) (r0 a : Vec3) (R1 R2 : ℝ), 0 ≤ R1 → R1 ≤ R2 → R2 < ‖a - r0‖ →
      (∫ x in closedBall a R2 \ closedBall a R1, newtonField gConst mExt r0 x) =
        (4 / 3 * pi * (R2 ^ 3 - R1 ^ 3)) • newtonField gConst mExt r0 a) := by
  sorry

/-- **Theorem 3 (Well-Posedness, Force-Average Invariance, Uniform-Field Invariance, Radial
Collinearity, Scale Independence, and Spherical-Symmetry Vanishing).**
For any `G_N > 0`, `M_ext > 0`, and `r0 : R^3`:
(i) `newtonField G_N M_ext r0` is a bijection from `R^3 \ {r0}` onto `R^3 \ {0}` with explicit
inverse `newtonFieldInv G_N M_ext r0`.
(ii) For every nonnegative integrable density `rho` of positive mass supported in `closedBall c R`
with `0 <= R < ||c - r0||` and every normalized Haar probability measure `mu` on `SO(3)`,
`rotatedForce` is nonvanishing and continuous, `effCenterOfGravity` is the unique witness of
`IsEffCenterOfGravity` for each `g : SO(3)` and is continuous and `mu`-integrable, the
`SO(3)`-averaged force equals `totalMass rho * newtonField G_N M_ext r0 c` (so the center of
gravity of the averaged force is always `c`, just as in any uniform field `g0 != 0`), and the
averaged center of gravity obeys `<C> - c = radialShift rho c r0 mu * outwardUnit c r0`,
independent of `G_N`, `M_ext`, and positive density rescaling `alpha * rho` (`alpha > 0`).
(iii) If `rho` is `SO(3)`-invariant about `c`, then `effCenterOfGravity ... g = c` for every
`g : SO(3)` and `<C> = c`; in particular, every concentric ball `closedBall c R0` (`R0 > 0`) with
radial density, spray-painted to any thickness `r > 0` and density `rhop > 0`, satisfies
`<C_G> = c` for all external sources `R0 + r < ||c - r0||`. -/
theorem eff_cog_wellposed_force_avg_and_radial [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    (gConst mExt : ℝ) (r0 : Vec3) (hg : 0 < gConst) (hmE : 0 < mExt) :
    ((∀ x : Vec3, x ≠ r0 → newtonField gConst mExt r0 x ≠ 0 ∧
        newtonFieldInv gConst mExt r0 (newtonField gConst mExt r0 x) = x) ∧
      (∀ w : Vec3, w ≠ 0 → newtonFieldInv gConst mExt r0 w ≠ r0 ∧
        newtonField gConst mExt r0 (newtonFieldInv gConst mExt r0 w) = w)) ∧
    (∀ (rho : Vec3 → ℝ) (c : Vec3) (R : ℝ), Integrable rho → (∀ x, 0 ≤ rho x) →
      (∀ x, R < ‖x - c‖ → rho x = 0) → 0 < totalMass rho →
      0 ≤ R → R < ‖c - r0‖ →
      (∀ g : SO3, rotatedForce rho gConst mExt r0 c g ≠ 0) ∧
      (∀ (g : SO3) (cg : Vec3), IsEffCenterOfGravity rho gConst mExt r0 c g cg ↔
          cg = effCenterOfGravity rho gConst mExt r0 c g) ∧
      Continuous (effCenterOfGravity rho gConst mExt r0 c) ∧
      Integrable (effCenterOfGravity rho gConst mExt r0 c) mu ∧
      (∫ g : SO3, rotatedForce rho gConst mExt r0 c g ∂mu) =
        totalMass rho • newtonField gConst mExt r0 c ∧
      newtonFieldInv gConst mExt r0
        ((totalMass rho)⁻¹ • ∫ g : SO3, rotatedForce rho gConst mExt r0 c g ∂mu) = c ∧
      (∀ g0 : Vec3, (∫ x : Vec3, rotatedDensity rho c 1 x • g0) = totalMass rho • g0) ∧
      avgCenterOfGravity rho gConst mExt r0 c mu - c = radialShift rho c r0 mu • outwardUnit c r0 ∧
      avgCenterOfGravity rho gConst mExt r0 c mu = avgCenterOfGravity rho 1 1 r0 c mu ∧
      (∀ alpha : ℝ, 0 < alpha → avgCenterOfGravity (fun x => alpha * rho x) gConst mExt r0 c mu =
          avgCenterOfGravity rho gConst mExt r0 c mu) ∧
      ((∀ (h : SO3) (x : Vec3), rho (c + rotVec h (x - c)) = rho x) →
        (∀ g : SO3, effCenterOfGravity rho gConst mExt r0 c g = c) ∧
        avgCenterOfGravity rho gConst mExt r0 c mu = c)) ∧
    (∀ (c : Vec3) (R0 r rhop : ℝ) (rhoK : Vec3 → ℝ), 0 < R0 → 0 < r → 0 < rhop → R0 + r < ‖c - r0‖ →
      Integrable rhoK → (∀ x, 0 ≤ rhoK x) →
      (∀ x, x ∉ closedBall c R0 → rhoK x = 0) → 0 < totalMass rhoK →
      (∀ (h : SO3) (x : Vec3), rhoK (c + rotVec h (x - c)) = rhoK x) →
      avgCenterOfGravity (paintDensity (closedBall c R0) r rhoK rhop) gConst mExt r0 c mu = c) := by
  sorry

/-- **Theorem 4 (Universal quadrupole-dipole `O(D^(-3))` master asymptotic and finite-`D`
bound).** For every integrable nonneg positive-mass density `rho` supported in `closedBall c R`
and every unit direction `e`, the normalized `SO(3)` Haar-averaged effective center of gravity at
source `r0(D) = c - D e` has vanishing `D^0, D^(-1), D^(-2)` shifts (even when `C_M(rho) != c`)
and exact leading asymptotic `lim_{D -> oo} D^3 (<C> - c) = c_3(rho, c) e` with
`c_3(rho, c) = -(3/80) ||Q_c||_F^2 + (3/20) <p, Q_c p>`, satisfies the exact finite-`D` error
bound `|Delta - c_3 / D^3| <= 2 * 10^8 R^5 / D^4` and uniform `O(R^4 / D^3)` bound for all
`D >= 40 R`, coincides with the pivot-quadrupole formula
`-(3/80) ||Q||_F^2 + (3/8) <p, Q p> - (21/40) ||p||^4`, and yields the exact separation formula
`||<C> - C_M(rho)||^2 = ||p - Delta e||^2` (hence `<C> != C_M` whenever `C_M != c` and `D` is
large, and `<C> != c` for all large `D` whenever `c_3(rho, c) != 0`). -/
theorem universal_quadrupole_dipole_asymptotic [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    (rho : Vec3 → ℝ) (gConst mExt R : ℝ) (c : Vec3)
    (hint : Integrable rho) (hnn : ∀ x, 0 ≤ rho x)
    (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0) (hm : 0 < totalMass rho)
    (hg : 0 < gConst) (hmE : 0 < mExt) (hR : 0 ≤ R) :
    ((∀ i j : Fin 3, centralQuadrupole rho i j = centralQuadrupole rho j i) ∧
      (∑ i : Fin 3, centralQuadrupole rho i i = 0) ∧
      quadrupoleDipoleCoeff rho c = -(3 / 80 : ℝ) * frobNormSq (quadrupoleTensor rho c) +
          (3 / 8 : ℝ) * quadForm (quadrupoleTensor rho c) (centerOfMass rho - c) -
          (21 / 40 : ℝ) * ‖centerOfMass rho - c‖ ^ 4) ∧
    (∀ r0 : Vec3, 0 < ‖c - r0‖ → 40 * R ≤ ‖c - r0‖ →
      |radialShift rho c r0 mu - quadrupoleDipoleCoeff rho c / ‖c - r0‖ ^ 3| ≤
          200000000 * R ^ 5 / ‖c - r0‖ ^ 4 ∧
      ‖avgCenterOfGravity rho gConst mExt r0 c mu - c‖ ≤ 5000002 * R ^ 4 / ‖c - r0‖ ^ 3) ∧
    (∀ e : Vec3, ‖e‖ = 1 → Tendsto
        (fun D : ℝ => (D ^ 3) • (avgCenterOfGravity rho gConst mExt (c - D • e) c mu - c))
        atTop (nhds (quadrupoleDipoleCoeff rho c • e)) ∧
      Tendsto (fun D : ℝ => D ^ 3 * radialShift rho c (c - D • e) mu)
        atTop (nhds (quadrupoleDipoleCoeff rho c))) ∧
    (∀ r0 : Vec3, R < ‖c - r0‖ → ‖avgCenterOfGravity rho gConst mExt r0 c mu - centerOfMass rho‖ =
        ‖radialShift rho c r0 mu • outwardUnit c r0 - (centerOfMass rho - c)‖) ∧
    (quadrupoleDipoleCoeff rho c ≠ 0 → ∃ D0 : ℝ, R < D0 ∧ ∀ r0 : Vec3, D0 ≤ ‖c - r0‖ →
        avgCenterOfGravity rho gConst mExt r0 c mu ≠ c ∧
        (0 < quadrupoleDipoleCoeff rho c → 0 < radialShift rho c r0 mu) ∧
        (quadrupoleDipoleCoeff rho c < 0 → radialShift rho c r0 mu < 0)) := by
  sorry

/-- **Theorem 5 (Universal attraction about the true center of mass and sharp `(3/32)` repulsion
threshold).**
(1) When rotating about `c = C_M(rho)`, `c_3(rho, C_M) = -(3/80) ||Q_c||_F^2 <= 0`, with strict
attraction `c_3(rho, C_M) < 0` (hence `radialShift < 0` for all sufficiently large `D`) iff
`Q_c != 0`.
(2) For an arbitrary pivot `c`, strict repulsion `c_3(rho, c) > 0` requires both `Q_c != 0` and
the strict dipole-quadrupole inequality `||C_M(rho) - c||^4 > (3/32) ||Q_c||_F^2` (and whenever
`||C_M(rho) - c||^4 <= (3/32) ||Q_c||_F^2`, one has `c_3(rho, c) <= 0`, with equality iff either
`Q_c = 0` or `Q_c` is strictly prolate uniaxial along `p = C_M(rho) - c` with
`(Q_c)_{ij} = (4/3) (3 p_i p_j - ||p||^2 delta_{ij})`).
(3) The constant `3/32` is sharp: for every `kappa > 3/32` and every `p != 0`, there exists a
nonzero real symmetric traceless `3 x 3` tensor `Q` with `-(3/80) ||Q||_F^2 + (3/20) p^T Q p > 0`
and `(3/32) ||Q||_F^2 < ||p||^4 < kappa ||Q||_F^2` (realized physically by eccentric spray-painted
balls as `lambda -> (3/7)+`, where `||p||^4 / ||Q_c||_F^2 = lambda^2 / (6 (1 - lambda)^2)`). -/
theorem central_attraction_and_sharp_repulsion_threshold (rho : Vec3 → ℝ) (c : Vec3) (R : ℝ)
    (hint : Integrable rho) (hnn : ∀ x, 0 ≤ rho x)
    (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0) :
    (quadrupoleDipoleCoeff rho (centerOfMass rho) =
        -(3 / 80 : ℝ) * frobNormSq (centralQuadrupole rho) ∧
      quadrupoleDipoleCoeff rho (centerOfMass rho) ≤ 0 ∧
      (quadrupoleDipoleCoeff rho (centerOfMass rho) < 0 ↔ centralQuadrupole rho ≠ 0)) ∧
    (0 < quadrupoleDipoleCoeff rho c → centralQuadrupole rho ≠ 0 ∧
      0 < quadForm (centralQuadrupole rho) (centerOfMass rho - c) ∧
      (3 / 32 : ℝ) * frobNormSq (centralQuadrupole rho) < ‖centerOfMass rho - c‖ ^ 4) ∧
    (‖centerOfMass rho - c‖ ^ 4 ≤ (3 / 32 : ℝ) * frobNormSq (centralQuadrupole rho) →
      quadrupoleDipoleCoeff rho c ≤ 0) ∧
    (∀ kappa : ℝ, 3 / 32 < kappa → (∀ p : Vec3, p ≠ 0 → ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
          Q ≠ 0 ∧ (∀ i j : Fin 3, Q i j = Q j i) ∧ (∑ i : Fin 3, Q i i = 0) ∧
          0 < -(3 / 80 : ℝ) * frobNormSq Q + (3 / 20 : ℝ) * quadForm Q p ∧
          (3 / 32 : ℝ) * frobNormSq Q < ‖p‖ ^ 4 ∧ ‖p‖ ^ 4 < kappa * frobNormSq Q) ∧
      (∃ lam : ℝ, 3 / 7 < lam ∧ lam < 1 ∧ 0 < paintedBallC3 lam ∧
        3 / 32 < lam ^ 2 / (6 * (1 - lam) ^ 2) ∧ lam ^ 2 / (6 * (1 - lam) ^ 2) < kappa)) := by
  sorry

/-- **Theorem 6 (Complete eccentric-core spray-painted ball phase transition at `lambda_* = 3/7`
and zero-exception non-vanishing).** For any ball `K = closedBall a0 R0` (`R0 > 0`) carrying an
integrable nonneg positive-mass substrate density `rhoK` supported in `closedBall c0 R1 subset K`
and radially symmetric about an eccentric center `c0 != a0` (`a = ||a0 - c0|| > 0`):
(1) Before painting, `C_{MK} = c0`, and for every external source `r0` (`R1 < ||c0 - r0||`),
`C_K(g) = c0` for every `g : SO(3)` and `<C_K> = c0` (`radialShift = 0`).
(2) After uniform spray painting of any thickness `r > 0` and density `rhop > 0`, letting
`M_p = rhop (4/3 pi ((R0 + r)^3 - R0^3)) > 0` and `lambda = M_p / (M_K + M_p) in (0, 1)`, one has
`paintBody K r = closedBall a0 (R0 + r)`, `C_{MG} = c0 + lambda (a0 - c0)`, exact leading
coefficient `c_3(rhoG, c0) = paintedBallC3 lambda * a^4`, exact sixth-order expansion
`|Delta_G - (c_3(lambda) a^4 / D^3 + c_5(lambda) a^6 / D^5)| <= 2 * 10^11 a^7 / D^6`, and exact
fifth-order critical limit `lim_{D -> oo} D^5 (<C_G> - c0) = (108/12005) a^6 e` at the unique
positive critical thickness `r_* = (R0^3 + 9 M_K / (16 pi rhop))^(1/3) - R0` (`lambda = 3/7`).
(3) Sign reversal & zero exceptions: thin paint (`0 < r < r_*`, `0 < lambda < 3/7`) shifts
`<C_G>` strictly toward the source (`radialShift < 0`); critical paint (`r = r_*`, `lambda = 3/7`)
and thick paint (`r > r_*`, `3/7 < lambda < 1`) shift `<C_G>` strictly away from the source
(`radialShift > 0`); in particular, for EVERY `r > 0` and EVERY `rhop > 0`, `<C_G> != C_{MK}`
for all sufficiently distant external sources `r0`. -/
theorem eccentric_painted_ball_phase_transition [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    (a0 c0 : Vec3) (R0 R1 gConst mExt : ℝ) (rhoK : Vec3 → ℝ)
    (ha : a0 ≠ c0) (hR0 : 0 < R0) (hR1 : 0 ≤ R1) (hsub : R1 + ‖a0 - c0‖ ≤ R0)
    (hg : 0 < gConst) (hmE : 0 < mExt)
    (hintK : Integrable rhoK) (hnnK : ∀ x, 0 ≤ rhoK x)
    (hsuppK : ∀ x, R1 < ‖x - c0‖ → rhoK x = 0)
    (hradK : ∀ g : SO3, ∀ x : Vec3, rhoK (c0 + rotVec g (x - c0)) = rhoK x)
    (hmK : 0 < totalMass rhoK) :
    (centerOfMass rhoK = c0 ∧ ∀ r0 : Vec3, R1 < ‖c0 - r0‖ →
        (∀ g : SO3, effCenterOfGravity rhoK gConst mExt r0 c0 g = c0) ∧
        avgCenterOfGravity rhoK gConst mExt r0 c0 mu = c0 ∧
        radialShift rhoK c0 r0 mu = 0) ∧
    (paintedBallC3 (3 / 7 : ℝ) = 0 ∧ paintedBallC5 (3 / 7 : ℝ) = (108 / 12005 : ℝ) ∧
      (∀ lam : ℝ, 0 < lam → lam < 3 / 7 → paintedBallC3 lam < 0) ∧
      (∀ lam : ℝ, 3 / 7 < lam → lam < 1 → 0 < paintedBallC3 lam)) ∧
    (∀ r rhop : ℝ, 0 < r → 0 < rhop →
      let K := closedBall a0 R0; let rhoG := paintDensity K r rhoK rhop; let a := ‖a0 - c0‖
      let mp := rhop * (4 / 3 * pi * ((R0 + r) ^ 3 - R0 ^ 3)); let lam := mp / (totalMass rhoK + mp)
      paintBody K r = closedBall a0 (R0 + r) ∧
      centerOfMass rhoG = c0 + lam • (a0 - c0) ∧
      quadrupoleDipoleCoeff rhoG c0 = paintedBallC3 lam * a ^ 4 ∧
      (∀ r0 : Vec3, R0 + r + a < ‖c0 - r0‖ → 16 * a ≤ ‖c0 - r0‖ →
        |radialShift rhoG c0 r0 mu - (paintedBallC3 lam * a ^ 4 / ‖c0 - r0‖ ^ 3 +
              paintedBallC5 lam * a ^ 6 / ‖c0 - r0‖ ^ 5)| ≤
          200000000000 * a ^ 7 / ‖c0 - r0‖ ^ 6) ∧
      (∀ e : Vec3, ‖e‖ = 1 → Tendsto (fun D : ℝ => D ^ 5 *
            (radialShift rhoG c0 (c0 - D • e) mu - paintedBallC3 lam * a ^ 4 / D ^ 3))
          atTop (nhds (paintedBallC5 lam * a ^ 6))) ∧
      (lam = 3 / 7 → ∀ e : Vec3, ‖e‖ = 1 → Tendsto
          (fun D : ℝ => (D ^ 5) • (avgCenterOfGravity rhoG gConst mExt (c0 - D • e) c0 mu - c0))
          atTop (nhds (((108 / 12005 : ℝ) * a ^ 6) • e))) ∧
      (∃ D0 : ℝ, R0 + r + a < D0 ∧ ∀ r0 : Vec3, D0 ≤ ‖c0 - r0‖ →
        avgCenterOfGravity rhoG gConst mExt r0 c0 mu ≠ centerOfMass rhoK ∧
        (lam < 3 / 7 → radialShift rhoG c0 r0 mu < 0) ∧
        (3 / 7 ≤ lam → 0 < radialShift rhoG c0 r0 mu))) ∧
    (∀ rhop : ℝ, 0 < rhop → ∃! rStar : ℝ, 0 < rStar ∧
        (R0 + rStar) ^ 3 = R0 ^ 3 + 9 * totalMass rhoK / (16 * pi * rhop) ∧
        (rhop * (4 / 3 * pi * ((R0 + rStar) ^ 3 - R0 ^ 3))) /
          (totalMass rhoK + rhop * (4 / 3 * pi * ((R0 + rStar) ^ 3 - R0 ^ 3))) = 3 / 7) := by
  sorry

/-- **Theorem 7 (Uniform Spray-Painted Hemisphere and Steiner-Point Drift).**
For the closed upper unit hemisphere `K = unitHemisphere` with uniform density `rho0 > 0`
(`rhoK = indicator K rho0`, painted with matching density `rhop = rho0` on `G_r \ K`, `r > 0`) and
every normalized Haar probability measure `mu` on `SO(3)`:
(i) `K` is compact and convex with nonempty interior, `volume.real K = (2/3) pi`,
`centerOfMass rhoK = (3/8) e_2`, `steinerPoint K mu = (1/4) e_2`, and
`c_3(rhoK, C_{MK}) = -729 / 163840 < 0`;
(ii) for every `r >= 0`, `volume.real (paintBody K r) = pi * hemiVolPoly r` and
`setCentroid (paintBody K r) = (hemiMomPoly r / hemiVolPoly r) e_2`, strictly decreasing on
`[0, infinity)` from `3/8` to `1/4` with `Tendsto (setCentroid (paintBody K r)) atTop (s(K))`;
(iii) for every `r > 0`, `rhoG = paintDensity K r rhoK rho0` satisfies
`centerOfMass rhoG = setCentroid (paintBody K r)`,
`centralQuadrupole rhoG = diag(-q_c(r), -q_c(r), 2 q_c(r))` with `q_c(r) = hemiQuadParam r < -9/64`,
`c_3(rhoG, C_{MK}) = -(9/40) q_c(r)^2 + (3/10) q_c(r) (c_z(r) - 3/8)^2 < -729 / 163840 < 0`,
and simultaneously `<C_{G_r}> != C_{MK}`, `<C_{G_r}> != <C_K>`, and
`radialShift rhoG C_{MK} r0 mu < radialShift rhoK C_{MK} r0 mu < 0` for all sufficiently distant
`r0`;
(iv) as `r -> infinity`, `c_3(rhoG, C_{MK}) / r^2 -> -81 pi^2 / 163840`. -/
theorem uniform_painted_hemisphere_and_steiner_limit [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    (rho0 gConst mExt : ℝ) (hrho0 : 0 < rho0) (hg : 0 < gConst) (hmE : 0 < mExt) :
    let K := unitHemisphere; let e2 : Vec3 := single 2 (1 : ℝ)
    let rhoK := indicator K (fun _ => rho0); let cK := centerOfMass rhoK
    (Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧ volume.real K = 2 / 3 * pi ∧
      cK = (3 / 8 : ℝ) • e2 ∧
      steinerPoint K mu = (1 / 4 : ℝ) • e2 ∧
      hemiQuadParam 0 = -(9 / 64 : ℝ) ∧
      quadrupoleDipoleCoeff rhoK cK = -(729 / 163840 : ℝ)) ∧
    ((∀ r : ℝ, 0 ≤ r → volume.real (paintBody K r) = pi * hemiVolPoly r ∧
        setCentroid (paintBody K r) = (hemiMomPoly r / hemiVolPoly r) • e2) ∧
      (∀ r1 r2 : ℝ, 0 ≤ r1 → r1 < r2 →
        hemiMomPoly r2 / hemiVolPoly r2 < hemiMomPoly r1 / hemiVolPoly r1) ∧
      (∀ r : ℝ, 0 < r → (1 / 4 : ℝ) < hemiMomPoly r / hemiVolPoly r ∧
        hemiMomPoly r / hemiVolPoly r < (3 / 8 : ℝ)) ∧
      Tendsto (fun r : ℝ => setCentroid (paintBody K r)) atTop (nhds (steinerPoint K mu))) ∧
    (∀ r : ℝ, 0 < r →
      let rhoG := paintDensity K r rhoK rho0
      let cz := hemiMomPoly r / hemiVolPoly r; let qc := hemiQuadParam r
      centerOfMass rhoG = cz • e2 ∧
      centralQuadrupole rhoG = diagonal ![-qc, -qc, 2 * qc] ∧
      qc < -(9 / 64 : ℝ) ∧
      quadrupoleDipoleCoeff rhoG cK =
        -(9 / 40 : ℝ) * qc ^ 2 + (3 / 10 : ℝ) * qc * (cz - 3 / 8) ^ 2 ∧
      quadrupoleDipoleCoeff rhoG cK < -(729 / 163840 : ℝ) ∧
      (∃ D0 : ℝ, 1 + r + 3 / 8 < D0 ∧ ∀ r0 : Vec3, D0 ≤ ‖cK - r0‖ →
        avgCenterOfGravity rhoK gConst mExt r0 cK mu ≠ cK ∧
        avgCenterOfGravity rhoG gConst mExt r0 cK mu ≠ cK ∧
        avgCenterOfGravity rhoG gConst mExt r0 cK mu ≠
          avgCenterOfGravity rhoK gConst mExt r0 cK mu ∧
        radialShift rhoG cK r0 mu < radialShift rhoK cK r0 mu ∧
        radialShift rhoK cK r0 mu < 0)) ∧
    Tendsto (fun r : ℝ => quadrupoleDipoleCoeff (paintDensity K r rhoK rho0) cK / r ^ 2)
      atTop (nhds (-(81 * pi ^ 2 / 163840 : ℝ))) := by
  sorry

/-- **Theorem 8 (Negative Resolution of MathOverflow #516065 across All Density Regimes).**
For every gravitational coupling `gConst > 0`, external mass `mExt > 0`, and normalized Haar
probability measure `mu` on `SO(3)`, uniform spray painting of a compact convex body `K` in `R^3`
with nonempty interior shifts its rotationally averaged effective Newtonian center of gravity
`<C_G>` (rotated about the original center of mass `C_{MK}`) away from `C_{MK}`:
(1) *(Everywhere-strictly-positive substrate density satisfying `<C_K> = C_{MK}` identically, with
zero exceptional coat parameters and all three shift regimes)*: there exist a compact convex body
`K` with nonempty interior and an integrable density `rhoK` with `1 <= rhoK(x)` for all `x in K`,
`rhoK(x) = 0` outside `K`, and `0 < totalMass rhoK`, such that for every exterior source `r0` with
`5 < ||C_{MK} - r0||`, `C_K(g) = C_{MK}` for all `g in SO(3)` and `<C_K> = C_{MK}`, yet for every
coat thickness `r > 0` and every paint density `rhop > 0` (with unique transition thickness `rStar`
given by `(4 + rStar)^3 = 64 + 729 / (4 rhop)`), for all sufficiently distant `r0`, every `g` has
effective center of gravity `C_G(g)` satisfying `IsEffCenterOfGravity`, `<C_G> != C_{MK}`,
`radialShift < 0` when `r < rStar`, `radialShift > 0` when `r >= rStar`, and at `r = rStar`,
`D^5 (<C_G> - C_{MK}) -> (108 / 12005) e`;
(2) *(Uniform-density convex body)*: for `K = unitHemisphere` with constant positive density
`rho0 > 0` and matching paint density `rho0` of any thickness `r > 0`, for all sufficiently distant
`r0`, `<C_K> != C_{MK}`, `<C_G> != C_{MK}`, and `<C_G> != <C_K>`. -/
theorem mathoverflow_516065 [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    (gConst mExt : ℝ) (hg : 0 < gConst) (hmE : 0 < mExt) :
    (∃ (K : Set Vec3) (rhoK : Vec3 → ℝ), Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
      Integrable rhoK ∧
      (∀ x ∈ K, (1 : ℝ) ≤ rhoK x) ∧
      (∀ x, x ∉ K → rhoK x = 0) ∧
      0 < totalMass rhoK ∧
      (∀ r0 : Vec3, 5 < ‖centerOfMass rhoK - r0‖ →
        (∀ g : SO3, IsEffCenterOfGravity rhoK gConst mExt r0 (centerOfMass rhoK) g
          (effCenterOfGravity rhoK gConst mExt r0 (centerOfMass rhoK) g) ∧
          effCenterOfGravity rhoK gConst mExt r0 (centerOfMass rhoK) g = centerOfMass rhoK) ∧
        avgCenterOfGravity rhoK gConst mExt r0 (centerOfMass rhoK) mu = centerOfMass rhoK) ∧
      (∀ r rhop : ℝ, 0 < r → 0 < rhop →
        let rhoG := paintDensity K r rhoK rhop
        ∃ rStar : ℝ, 0 < rStar ∧ (4 + rStar) ^ 3 = 64 + 729 / (4 * rhop) ∧
          (r = rStar → ∀ e : Vec3, ‖e‖ = 1 → Tendsto
              (fun D : ℝ => (D ^ 5) • (avgCenterOfGravity rhoG gConst mExt
                (centerOfMass rhoK - D • e) (centerOfMass rhoK) mu - centerOfMass rhoK))
              atTop (nhds ((108 / 12005 : ℝ) • e))) ∧
          (∃ D0 : ℝ, 5 + r < D0 ∧ ∀ r0 : Vec3, D0 ≤ ‖centerOfMass rhoK - r0‖ →
            (∀ x ∈ paintBody K r, ‖x - centerOfMass rhoK‖ < ‖r0 - centerOfMass rhoK‖) ∧
            (∀ g : SO3, IsEffCenterOfGravity rhoG gConst mExt r0 (centerOfMass rhoK) g
              (effCenterOfGravity rhoG gConst mExt r0 (centerOfMass rhoK) g)) ∧
            avgCenterOfGravity rhoG gConst mExt r0 (centerOfMass rhoK) mu ≠ centerOfMass rhoK ∧
            (r < rStar → radialShift rhoG (centerOfMass rhoK) r0 mu < 0) ∧
            (rStar ≤ r → 0 < radialShift rhoG (centerOfMass rhoK) r0 mu)))) ∧
    (∀ rho0 r : ℝ, 0 < rho0 → 0 < r →
      let K := unitHemisphere
      let rhoK := indicator K (fun _ => rho0); let rhoG := paintDensity K r rhoK rho0
      Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
      (∀ x ∈ K, rhoK x = rho0) ∧ (∀ x, x ∉ K → rhoK x = 0) ∧
      ∃ D0 : ℝ, 1 + r + 3 / 8 < D0 ∧ ∀ r0 : Vec3, D0 ≤ ‖centerOfMass rhoK - r0‖ →
        avgCenterOfGravity rhoK gConst mExt r0 (centerOfMass rhoK) mu ≠ centerOfMass rhoK ∧
        avgCenterOfGravity rhoG gConst mExt r0 (centerOfMass rhoK) mu ≠ centerOfMass rhoK ∧
        avgCenterOfGravity rhoG gConst mExt r0 (centerOfMass rhoK) mu ≠
          avgCenterOfGravity rhoK gConst mExt r0 (centerOfMass rhoK) mu) := by
  sorry

end

end Mathoverflow516065

end
