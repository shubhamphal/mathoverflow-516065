module
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
@[expose] public section
/-!
# Rotationally Averaged Center of Gravity of Spray-Painted Convex Bodies (MathOverflow #516065)
Complete resolution of Peter El Ghazal's MathOverflow question #516065 on the normalized `SO(3)`
Haar-averaged effective center of gravity of a uniformly spray-painted convex body in an external
point-mass Newtonian gravitational field:
1. Parallel-body identity `paintBody K r = minkowskiSum K B_r = {x | infDist x K <= r}`,
   measurability, mass additivity, and exact paint-shell centroid displacement.
2. Existence, uniqueness, and bi-invariance of normalized Haar probability measure on `SO(3)`,
   exact Archimedes uniform `[-1, 1]` projection law, isotropic spherical moment tensors of
   degrees `1..4`, and exterior/interior 3D Newton shell theorems for orbits, balls, and shells.
3. Exact bijection and inverse of the external Newtonian field, unique existence, continuity, and
   integrability of the effective center of gravity, force-average invariance `<F> = M g(c)` and
   uniform-field invariance, strict radial collinearity and coupling/mass scale independence of
   `<C_G> - c`, and exact vanishing for `SO(3)`-symmetric bodies and concentric painted balls.
4. Universal quadrupole-dipole `O(D^(-3))` master asymptotic
   `lim_{D -> oo} D^3 (<C_G> - c) = (-(3/80) ||Q_c||_F^2 + (3/20) <p, Q_c p>) e`
   (with exact vanishing of orders `D^0, D^(-1), D^(-2)` even when `p = C_M - c != 0`), pivot
   quadrupole equivalence, uniform finite-`D` `O(R^4 / D^3)` bound, and distance to `C_{MG}`.
5. Universal attraction `c_3 <= 0` when rotating about the true center of mass (`c_3 < 0` iff
   `Q_c != 0`) and the sharp repulsion threshold `||p||^4 > (3/32) ||Q_c||_F^2`.
6. Complete eccentric-core spray-painted ball phase diagram: exact unpainted identity
   `C_K(g) = C_{MK}`, leading shift `(3/40) lambda^2 (1 - lambda) (7 lambda - 3) a^4`, sign
   reversal at `lambda_* = 3/7` (attraction for `0 < lambda < 3/7`, repulsion for
   `3/7 < lambda < 1`), exact fifth-order law with `c_5(3/7) = (108/12005) a^6 > 0`, and
   zero-exception non-vanishing `<C_G> != C_{MK}` for every thickness `r > 0` and density
   `rhop > 0`.
7. Exact closed-form Steiner parallel-volume, first-moment, Steiner-point limit `(0, 0, 1/4)`,
   central quadrupole, strict shift `<C_{G_r}> != C_{MK}` and `<C_{G_r}> != <C_K>`, and quadratic
   large-thickness growth `c_3(G_r) / r^2 -> -81 pi^2 / 163840` for a uniform unit hemisphere.
8. Direct negative resolution of MathOverflow #516065 (including both vanishing-outside-core and
   everywhere-strictly-positive substrate densities satisfying `<C_K> = C_{MK}`, as well as
   uniform substrate density).
-/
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
private lemma pl0 {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n :=
  pow_le_pow_left₀ ha h n
private lemma s0n (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x
private lemma mnn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb
private lemma pnz {a : ℝ} (n : ℕ) (h : a ≠ 0) : a ^ n ≠ 0 := pow_ne_zero n h
private lemma ic0 {a : ℝ} (h : a ≠ 0) : a⁻¹ * a = 1 := inv_mul_cancel₀ h
private lemma mc0 {a : ℝ} (h : a ≠ 0) : a * a⁻¹ = 1 := mul_inv_cancel₀ h
private lemma ain (x y : Vec3) : |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
private lemma mCB {x : Vec3} {r : ℝ} : MeasurableSet (closedBall x r) := measurableSet_closedBall
private lemma kCB (x : Vec3) (r : ℝ) : IsCompact (closedBall x r) := isCompact_closedBall x r
private lemma cAp (i : Fin 3) : Continuous fun x : Vec3 => x i := PiLp.continuous_apply 2 _ i
private lemma of_forall {α : Type*} {l : Filter α} {p : α → Prop} (h : ∀ x, p x) :
    ∀ᶠ x in l, p x := Eventually.of_forall h
private lemma addI {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg
private lemma subI {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg
private lemma addIV {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → Vec3} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg
private lemma subIV {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → Vec3} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg
private lemma iaddR {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x + g x) ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ :=
  integral_add hf hg
private lemma isubR {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x - g x) ∂μ) = (∫ x, f x ∂μ) - ∫ x, g x ∂μ :=
  integral_sub hf hg
private lemma cAdd {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x + g x) := hf.add hg
private lemma cSub {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x - g x) := hf.sub hg
private lemma cMul {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x * g x) := hf.mul hg
private lemma mll {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c :=
  mul_le_mul_of_nonneg_left h ha
private lemma mlr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
private lemma pnn {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ a ^ n := pow_nonneg ha n
private lemma ann (a : ℝ) : 0 ≤ |a| := abs_nonneg a
private lemma n0 (n : ℕ) [n.AtLeastTwo] : (0 : ℝ) ≤ ofNat(n) := Nat.ofNat_nonneg n
private lemma q0 (a b : ℕ) [a.AtLeastTwo] [b.AtLeastTwo] : (0 : ℝ) ≤ ofNat(a) / ofNat(b) :=
  div_nonneg (n0 a) (n0 b)
private lemma bL {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
private lemma ab3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ c).trans (add_le_add (abs_add_le a b) le_rfl)
private lemma ab4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
  (abs_add_le _ d).trans (add_le_add (ab3 a b c) le_rfl)
private lemma ab5 (a b c d e : ℝ) : |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| :=
  (abs_add_le _ e).trans (add_le_add (ab4 a b c d) le_rfl)
private lemma ab6 (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| :=
  (abs_add_le _ f).trans (add_le_add (ab5 a b c d e) le_rfl)
private lemma ab7 (a b c d e f g : ℝ) :
    |a + b + c + d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| :=
  (abs_add_le _ g).trans (add_le_add (ab6 a b c d e f) le_rfl)
private lemma abA {a b x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) : |a + b| ≤ x + y :=
  (abs_add_le a b).trans (add_le_add ha hb)
private lemma abS {a b x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) : |a - b| ≤ x + y :=
  (abs_sub a b).trans (add_le_add ha hb)
private lemma abM (c : ℝ) {a x : ℝ} (ha : |a| ≤ x) : |c * a| ≤ |c| * x :=
  (abs_mul c a).trans_le (mll ha (ann c))
private lemma ab1 (c : ℝ) {a : ℝ} (ha : |a| ≤ 1) : |c * a| ≤ |c| :=
  (abs_mul c a).trans_le (mul_le_of_le_one_right (ann c) ha)
private lemma abMM (c : ℝ) {a x u : ℝ} (ha : |a| ≤ x * u) : |c * a| ≤ (|c| * x) * u := by
  rw [abs_mul, mul_assoc]; exact mll ha (ann c)
private lemma abAU {a b x y u : ℝ} (ha : |a| ≤ x * u) (hb : |b| ≤ y * u) :
    |a + b| ≤ (x + y) * u := by rw [add_mul]; exact abA ha hb
private lemma abSU {a b x y u : ℝ} (ha : |a| ≤ x * u) (hb : |b| ≤ y * u) :
    |a - b| ≤ (x + y) * u := by rw [add_mul]; exact abS ha hb
private lemma nm4 (a b c d : Vec3) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le _ d).trans (add_le_add
    ((norm_add_le _ c).trans (add_le_add (norm_add_le a b) le_rfl)) le_rfl)
private lemma mQ {c a x : ℝ} (hc : 0 ≤ c) (ha : |a| ≤ x) : |c * a| ≤ c * x := by
  rw [abs_mul, abs_of_nonneg hc]; exact mll ha hc
private lemma mQU {c a x u : ℝ} (hc : 0 ≤ c) (ha : |a| ≤ x * u) : |c * a| ≤ (c * x) * u := by
  rw [mul_assoc]; exact mQ hc ha
private lemma icm {α : Type*} [MeasurableSpace α] {μ : Measure α} (r : ℝ) (f : α → ℝ) :
    (∫ x, r * f x ∂μ) = r * ∫ x, f x ∂μ := integral_const_mul r f
private lemma ivm {a b : ℝ} (r : ℝ) (f : ℝ → ℝ) :
    (∫ x in a..b, r * f x) = r * ∫ x in a..b, f x := intervalIntegral.integral_const_mul r f
private lemma imc {α : Type*} [MeasurableSpace α] {μ : Measure α} (r : ℝ) (f : α → ℝ) :
    (∫ x, f x * r ∂μ) = (∫ x, f x ∂μ) * r := integral_mul_const r f
private lemma ivA {a b : ℝ} {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) :
    (∫ x in a..b, (f x + g x)) = (∫ x in a..b, f x) + ∫ x in a..b, g x :=
  intervalIntegral.integral_add hf hg
private lemma ivS {a b : ℝ} {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) :
    (∫ x in a..b, (f x - g x)) = (∫ x in a..b, f x) - ∫ x in a..b, g x :=
  intervalIntegral.integral_sub hf hg
private lemma iiR {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) {f : α → ℝ} : (∫ x, s.indicator f x ∂μ) = ∫ x in s, f x ∂μ :=
  integral_indicator hs
private lemma iiV {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) {f : α → Vec3} : (∫ x, s.indicator f x ∂μ) = ∫ x in s, f x ∂μ :=
  integral_indicator hs
private lemma scR {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} (c : ℝ) :
    (∫ _ in s, c ∂μ) = μ.real s * c := setIntegral_const c
private lemma ivc {a b : ℝ} (c : ℝ) : (∫ _ in a..b, c) = (b - a) * c :=
  intervalIntegral.integral_const c
private lemma ivz {a b : ℝ} : (∫ _ in a..b, (0 : ℝ)) = 0 := intervalIntegral.integral_zero
private lemma ivcg {a b : ℝ} {f g : ℝ → ℝ} (h : Set.EqOn f g (Set.uIcc a b)) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := intervalIntegral.integral_congr h
private lemma isV {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : ℝ) (f : α → Vec3) :
    (∫ x, c • f x ∂μ) = c • ∫ x, f x ∂μ := integral_smul c f
private lemma iscV {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) (v : Vec3) :
    (∫ x, f x • v ∂μ) = (∫ x, f x ∂μ) • v := integral_smul_const f v
private lemma isl (x y : Vec3) (r : ℝ) : inner ℝ (r • x) y = r * inner ℝ x y :=
  real_inner_smul_left x y r
private lemma isr (x y : Vec3) (r : ℝ) : inner ℝ x (r • y) = r * inner ℝ x y :=
  real_inner_smul_right x y r
private lemma icV (x y : Vec3) : inner ℝ y x = inner ℝ x y := real_inner_comm x y
private lemma isn (x : Vec3) : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
private lemma ial (x y z : Vec3) : inner ℝ (x + y) z = inner ℝ x z + inner ℝ y z :=
  inner_add_left x y z
private lemma iar (x y z : Vec3) : inner ℝ x (y + z) = inner ℝ x y + inner ℝ x z :=
  inner_add_right x y z
private lemma isL (x y z : Vec3) : inner ℝ (x - y) z = inner ℝ x z - inner ℝ y z :=
  inner_sub_left x y z
private lemma isR (x y z : Vec3) : inner ℝ x (y - z) = inner ℝ x y - inner ℝ x z :=
  inner_sub_right x y z
private lemma izR {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    (∫ _ : α, (0 : ℝ) ∂μ) = 0 := integral_zero α ℝ
private lemma cmI {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) (c : ℝ) : Integrable (fun x => c * f x) μ := hf.const_mul c
private lemma cCM {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) (c : ℝ) : Continuous (fun x => c * f x) := hf.const_mul c
private lemma ivCM {a b : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) (c : ℝ) :
    IntervalIntegrable (fun x => c * f x) volume a b := hf.const_mul c
private lemma smcV {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) (v : Vec3) : Integrable (fun x => f x • v) μ := hf.smul_const v
private lemma iaddV {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → Vec3} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x + g x) ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := integral_add hf hg
private lemma isubV {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → Vec3} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x - g x) ∂μ) = (∫ x, f x ∂μ) - ∫ x, g x ∂μ := integral_sub hf hg
private lemma isF3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : Fin 3 → α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) : (∫ x, (∑ i : Fin 3, f i x) ∂μ) = ∑ i : Fin 3, ∫ x, f i x ∂μ :=
  integral_finsetSum Finset.univ fun i _ => hf i
private lemma igF3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : Fin 3 → α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) : Integrable (fun x => ∑ i : Fin 3, f i x) μ :=
  integrable_finsetSum Finset.univ fun i _ => hf i

/-! ### 1: Parallel-body geometry, measurability, mass, and centroid shift -/
private lemma v3_app (a b c : ℝ) (i : Fin 3) :
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c] i = ![a, b, c] i :=
  rfl
private noncomputable def v3M (a b c : ℝ) : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]
private noncomputable def eBs (i : Fin 3) : Vec3 := single i (1 : ℝ)
private lemma eBasis_norm (i : Fin 3) : ‖eBs i‖ = 1 := by
  simp [eBs]
private lemma inV3 (x y : Vec3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, sum_univ_three, mul_comm]
private lemma nsq_v3 (x : Vec3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← isn, inV3]; ring
private lemma pBm {K : Set Vec3} (hK : IsClosed K) {r : ℝ} (hr : 0 ≤ r) :
    paintBody K r = minkowskiSum K (closedBall (0 : Vec3) r) := by
  ext x
  constructor
  · rintro (hx | ⟨⟨y, hy, b, hb, rfl⟩, _⟩)
    · exact ⟨x, hx, 0, mem_closedBall_self hr, (add_zero x).symm⟩
    · exact ⟨y, hK.frontier_subset hy, b, hb, rfl⟩
  · rintro ⟨k, hk, b, hb, rfl⟩
    by_cases hxk : k + b ∈ K
    · exact Or.inl hxk
    · refine Or.inr ⟨?_, hxk⟩
      have heJ : ‖b‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hb
      let S : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ k + t • b ∈ K}
      have hgW : S.Nonempty := ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simpa using hk⟩
      have her : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
      have hcont : Continuous (fun t : ℝ => k + t • b) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hbY : IsClosed S := isClosed_Icc.inter (hK.preimage hcont); let t0 : ℝ := sSup S
      have haC : t0 ∈ S := hbY.csSup_mem hgW her; have hhB : t0 < 1 :=
        lt_of_le_of_ne haC.1.2 (fun h => hxk (by simpa [h] using haC.2))
      have hgj : k + t0 • b ∈ frontier K := by
        rw [frontier_eq_closure_inter_closure]
        refine ⟨subset_closure haC.2, Metric.mem_closure_iff.mpr fun eps heps => ?_⟩
        by_cases hb0 : ‖b‖ = 0
        · exact absurd (by simpa [norm_eq_zero.mp hb0] using hk) hxk
        · have hgc : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb0)
          let d : ℝ := min ((1 - t0) / 2) (eps / (2 * ‖b‖))
          have hgk : 0 < d := lt_min (by linarith) (div_pos heps (by positivity))
          have hgf : t0 + d ≤ 1 := by have : d ≤ (1 - t0) / 2 := min_le_left _ _; linarith
          have heS : k + (t0 + d) • b ∉ K := fun hmem => by
            have hle : t0 + d ≤ t0 := le_csSup her ⟨⟨by linarith [haC.1.1], hgf⟩, hmem⟩
            linarith
          refine ⟨k + (t0 + d) • b, heS, ?_⟩
          have hdist : dist (k + t0 • b) (k + (t0 + d) • b) = d * ‖b‖ := by
            rw [dist_eq_norm]
            have : (k + t0 • b) - (k + (t0 + d) • b) = (-d) • b := by rw [add_smul]; module
            rw [this, norm_smul, norm_eq_abs, abs_neg, abs_of_pos hgk]
          rw [hdist]; have hd2 : d ≤ eps / (2 * ‖b‖) := min_le_right _ _
          have : d * ‖b‖ ≤ eps / 2 := by
            calc d * ‖b‖ ≤ eps / (2 * ‖b‖) * ‖b‖ := mlr hd2 (hgc.le)
              _ = eps / 2 := by
                  simp only [div_eq_mul_inv, mul_inv]; trans eps * 2⁻¹ * (‖b‖ * ‖b‖⁻¹)
                  · ring
                  · rw [mc0 hgc.ne', mul_one]
          linarith
      refine ⟨k + t0 • b, hgj, (1 - t0) • b, ?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, norm_eq_abs, abs_of_nonneg (by linarith)]
        have h1 : 1 - t0 ≤ 1 := by linarith [haC.1.1]
        exact le_trans (mul_le_of_le_one_left (norm_nonneg b) h1) heJ
      · rw [sub_smul, one_smul]; abel
private lemma min_clo {K : Set Vec3} (hK : IsCompact K) (hne : K.Nonempty) (r : ℝ) :
    minkowskiSum K (closedBall (0 : Vec3) r) = {x : Vec3 | Metric.infDist x K ≤ r} := by
  ext x
  constructor
  · rintro ⟨y, hy, b, hb, rfl⟩
    have heJ : ‖b‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hb
    calc Metric.infDist (y + b) K ≤ dist (y + b) y := Metric.infDist_le_dist_of_mem hy
      _ = ‖b‖ := by simp [dist_eq_norm]
      _ ≤ r := heJ
  · intro hx; obtain ⟨y, hy, hxy⟩ := hK.exists_infDist_eq_dist hne x
    refine ⟨y, hy, x - y, ?_, by abel⟩
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, ← hxy]; exact hx
private lemma cMk {A B : Set Vec3} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (minkowskiSum A B) := by
  have heq : minkowskiSum A B = (fun p : Vec3 × Vec3 => p.1 + p.2) '' (A ×ˢ B) := by
    ext x; simp only [minkowskiSum, Set.mem_ofPred, mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩; exact ⟨y, z, ⟨hy, hz⟩, rfl⟩
    · rintro ⟨y, z, ⟨hy, hz⟩, rfl⟩; exact ⟨y, hy, z, hz, rfl⟩
  rw [heq]; exact (hA.prod hB).image (continuous_fst.add continuous_snd)
private lemma cvx_mink {A B : Set Vec3} (hA : Convex ℝ A) (hB : Convex ℝ B) :
    Convex ℝ (minkowskiSum A B) := by
  rintro _ ⟨y1, hy1, z1, hz1, rfl⟩ _ ⟨y2, hy2, z2, hz2, rfl⟩ a b ha hb hab
  refine ⟨a • y1 + b • y2, hA hy1 hy2 ha hb hab, a • z1 + b • z2, hB hz1 hz2 ha hb hab, ?_⟩
  module
private lemma sh_oball {K : Set Vec3} (hK : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ x0 : Vec3, ball x0 (r / 3) ⊆ paintBody K r \ K := by
  let u : Vec3 := eBs 0; have hu : ‖u‖ = 1 := eBasis_norm 0
  have hcont : ContinuousOn (fun y : Vec3 => inner ℝ y u) K :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨y0, hy0, hmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨y0 + ((2 * r / 3 : ℝ)) • u, fun x hx => ?_⟩
  have hdist : ‖x - (y0 + (2 * r / 3 : ℝ) • u)‖ < r / 3 := by
    simpa [mem_ball, dist_eq_norm] using hx
  constructor
  · rw [pBm hK.isClosed (hr.le)]
    refine ⟨y0, hy0, x - y0, ?_, by abel⟩
    rw [mem_closedBall, dist_zero_right]
    have hsplit : x - y0 = (x - (y0 + (2 * r / 3 : ℝ) • u)) + (2 * r / 3 : ℝ) • u := by abel
    rw [hsplit]
    calc ‖(x - (y0 + (2 * r / 3 : ℝ) • u)) + (2 * r / 3 : ℝ) • u‖
        ≤ ‖x - (y0 + (2 * r / 3 : ℝ) • u)‖ + ‖(2 * r / 3 : ℝ) • u‖ := norm_add_le _ _
      _ ≤ r / 3 + 2 * r / 3 := by
          rw [norm_smul, hu, mul_one, norm_eq_abs, abs_of_pos (by positivity)]; linarith
      _ = r := by ring
  · intro hxK; have hle : inner ℝ x u ≤ inner ℝ y0 u := hmax hxK
    have hdiff : inner ℝ (x - (y0 + (2 * r / 3 : ℝ) • u)) u =
          inner ℝ x u - inner ℝ y0 u - 2 * r / 3 := by
      rw [isL, ial, isl, isn, hu]; ring
    have hcs : |inner ℝ (x - (y0 + (2 * r / 3 : ℝ) • u)) u| ≤ ‖x - (y0 + (2 * r / 3 : ℝ) • u)‖ := by
      simpa [hu] using ain (x - (y0 + (2 * r / 3 : ℝ) • u)) u
    rw [abs_le] at hcs; linarith [hcs.1]
private lemma sh_vpos {K : Set Vec3} (hK : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    0 < volume (paintBody K r \ K) ∧ volume (paintBody K r \ K) < ⊤ := by
  have haf : IsCompact (paintBody K r) := by rw [pBm hK.isClosed (hr.le)]; exact cMk hK (kCB 0 r)
  obtain ⟨x0, hsub⟩ := sh_oball hK hne hr
  refine ⟨lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub),
    lt_of_le_of_lt (MeasureTheory.measure_mono sdiff_subset) haf.measure_lt_top⟩
  exact Metric.measure_ball_pos volume x0 (by positivity)
private lemma she_vol {K : Set Vec3} (hK : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (paintBody K r \ K) := by
  obtain ⟨hpos, hfin⟩ := sh_vpos hK hne hr; exact ENNReal.toReal_pos (hpos.ne') (ne_of_lt hfin)
private lemma pDens_add {K : Set Vec3} {r : ℝ} {rhoK : Vec3 → ℝ}
    (hsupp : ∀ x, x ∉ K → rhoK x = 0) (rhop : ℝ) :
    paintDensity K r rhoK rhop =
      fun x => rhoK x + indicator (paintBody K r \ K) (fun _ => rhop) x := by
  ext x
  by_cases hxK : x ∈ K
  · simp [paintDensity, hxK]
  · simp [paintDensity, hxK, hsupp x hxK]
private lemma int_pai {K : Set Vec3} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r)
    {rhoK : Vec3 → ℝ} (hint : Integrable rhoK)
    (hsupp : ∀ x, x ∉ K → rhoK x = 0) (rhop : ℝ) :
    Integrable (paintDensity K r rhoK rhop) := by
  rw [pDens_add hsupp rhop]
  have haf : IsCompact (paintBody K r) := by rw [pBm hK.isClosed hr]; exact cMk hK (kCB 0 r)
  have hmeas : MeasurableSet (paintBody K r \ K) :=
    haf.isClosed.measurableSet.diff hK.isClosed.measurableSet
  have hfin : volume (paintBody K r \ K) < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono sdiff_subset) haf.measure_lt_top
  exact hint.add ((integrableOn_const hfin.ne).integrable_indicator hmeas)
private lemma int_smu {rho : Vec3 → ℝ} {R : ℝ}
    (hint : Integrable rho) (hsupp : ∀ x, R < ‖x‖ → rho x = 0) :
    Integrable (fun x : Vec3 => rho x • x) := by
  refine (hint.norm.mul_const (max R 0)).mono' ?_ ?_
  · exact hint.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable
  · filter_upwards with x
    rw [norm_smul, norm_eq_abs]
    by_cases hx : ‖x‖ ≤ R
    · exact mll (le_trans hx (le_max_left R 0)) (ann _)
    · have h0 : rho x = 0 := hsupp x (lt_of_not_ge hx); simp [h0]
private lemma int_smul {rho : Vec3 → ℝ} {S : Set Vec3} (hS : IsCompact S) (hint : Integrable rho)
    (hsupp : ∀ x, x ∉ S → rho x = 0) :
    Integrable (fun x : Vec3 => rho x • x) := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : Vec3)
  refine int_smu (R := R) hint fun x hx => hsupp x fun hxS => ?_
  have : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hxS
  linarith
private lemma tot_pai {K : Set Vec3} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r)
    {rhoK : Vec3 → ℝ} (hint : Integrable rhoK)
    (hsupp : ∀ x, x ∉ K → rhoK x = 0) (rhop : ℝ) :
    totalMass (paintDensity K r rhoK rhop) =
      totalMass rhoK + rhop * volume.real (paintBody K r \ K) := by
  have haf : IsCompact (paintBody K r) := by rw [pBm hK.isClosed hr]; exact cMk hK (kCB 0 r)
  have hmeas : MeasurableSet (paintBody K r \ K) :=
    haf.isClosed.measurableSet.diff hK.isClosed.measurableSet
  have hfin : volume (paintBody K r \ K) < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono sdiff_subset) haf.measure_lt_top
  have hind : Integrable (indicator (paintBody K r \ K) (fun _ : Vec3 => rhop)) :=
    (integrableOn_const hfin.ne).integrable_indicator hmeas
  unfold totalMass; rw [pDens_add hsupp rhop, iaddR hint hind, iiR hmeas, scR, mul_comm]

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
  intro G rhoG vShell lam
  have haQ : G = minkowskiSum K (closedBall (0 : Vec3) r) := pBm hK.isClosed (hr.le)
  have heQ : G = {x : Vec3 | Metric.infDist x K ≤ r} := haQ.trans (min_clo hK hne r)
  have haf : IsCompact G := by rw [haQ]; exact cMk hK (kCB 0 r)
  have heC : Convex ℝ K → Convex ℝ G := fun hc => by
    rw [haQ]; exact cvx_mink hc (convex_closedBall 0 r)
  have hgO : (interior G).Nonempty := by
    obtain ⟨x0, hsub⟩ := sh_oball hK hne hr
    exact ⟨x0, mem_interior.mpr ⟨ball x0 (r / 3), hsub.trans sdiff_subset, isOpen_ball,
        mem_ball_self (by positivity)⟩⟩
  have hbb : 0 < vShell := she_vol hK hne hr
  have hintG : Integrable rhoG := int_pai hK (hr.le) hint hsupp rhop
  have hnnG : ∀ x, 0 ≤ rhoG x := fun x => add_nonneg (Set.indicator_apply_nonneg fun _ => hnn x)
      (Set.indicator_apply_nonneg fun _ => hrhop.le)
  have hsuppG : ∀ x, x ∉ G → rhoG x = 0 := fun x hx => by
    have hxK : x ∉ K := fun h => hx (Set.mem_union_left _ h)
    have hxd : x ∉ G \ K := fun h => hx h.1
    change K.indicator rhoK x + (G \ K).indicator (fun _ => rhop) x = 0
    rw [indicator_of_notMem hxK, indicator_of_notMem hxd, add_zero]
  have hmass : totalMass rhoG = totalMass rhoK + rhop * vShell := tot_pai hK (hr.le) hint hsupp rhop
  have haj : 0 < rhop * vShell := mul_pos hrhop hbb
  have haa : 0 < totalMass rhoG := by linarith
  have hbw : 0 < lam := div_pos haj haa
  have hbj : lam < 1 := (div_lt_one haa).mpr (by linarith)
  have hshift : centerOfMass rhoG - centerOfMass rhoK =
        lam • (setCentroid (G \ K) - centerOfMass rhoK) := by
    have hmeas : MeasurableSet (G \ K) := haf.isClosed.measurableSet.diff hK.isClosed.measurableSet
    have hgs : Integrable (fun x : Vec3 => rhoK x • x) := int_smul hK hint hsupp
    let indF : Vec3 → ℝ := indicator (G \ K) (fun _ => rhop); have hdK : Integrable indF := by
      have hfin : volume (G \ K) < ⊤ := (sh_vpos hK hne hr).2
      exact (integrableOn_const hfin.ne).integrable_indicator hmeas
    have hdM : Integrable (fun x : Vec3 => indF x • x) :=
      int_smul haf hdK fun x hx =>
        indicator_of_notMem (fun h => hx h.1) _
    have hfun : (fun x : Vec3 => rhoG x • x) = fun x : Vec3 => rhoK x • x + indF x • x := by
      funext x; have h := congr_fun (pDens_add (r := r) hsupp rhop) x
      change rhoG x • x = rhoK x • x + indF x • x
      rw [show rhoG x = rhoK x + indF x from h, add_smul]
    have hbg : (∫ x : Vec3, indF x • x) = rhop • ∫ x in G \ K, x := by
      have h1 : (fun x : Vec3 => indF x • x) = indicator (G \ K) (fun x : Vec3 => rhop • x) := by
        ext x; by_cases hx : x ∈ G \ K <;> simp [indF, hx]
      rw [h1, iiV hmeas, isV]
    have hmomG : (∫ x : Vec3, rhoG x • x) =
        totalMass rhoK • centerOfMass rhoK + (rhop * vShell) • setCentroid (G \ K) := by
      rw [hfun, iaddV hgs hdM, hbg]
      have hk1 : totalMass rhoK • centerOfMass rhoK = ∫ x : Vec3, rhoK x • x := by
        unfold centerOfMass; rw [smul_smul, mc0 (hmK.ne'), one_smul]
      have hs1 : (rhop * vShell) • setCentroid (G \ K) = rhop • ∫ x in G \ K, x := by
        unfold setCentroid; rw [smul_smul, mul_assoc, mc0 (hbb.ne'), mul_one]
      rw [hk1, hs1]
    have hcmG : centerOfMass rhoG = (totalMass rhoK / totalMass rhoG) • centerOfMass rhoK +
          lam • setCentroid (G \ K) := by
      change (totalMass rhoG)⁻¹ • (∫ x : Vec3, rhoG x • x) = _
      rw [hmomG, smul_add, smul_smul, smul_smul]; simp only [lam, div_eq_inv_mul]
    rw [hcmG, smul_sub]
    have hcoeff : totalMass rhoK / totalMass rhoG = 1 - lam := by
      dsimp only [lam]; rw [div_eq_iff haa.ne', sub_mul, one_mul, div_mul_cancel₀ _ haa.ne']
      linarith
    rw [hcoeff, sub_smul, one_smul]; abel
  have hiff : centerOfMass rhoG = centerOfMass rhoK ↔ setCentroid (G \ K) = centerOfMass rhoK := by
    rw [← sub_eq_zero, hshift, smul_eq_zero, or_iff_right (hbw.ne'), sub_eq_zero]
  exact ⟨haQ, heQ, haf, heC, hgO, hbb, hintG, hnnG, hsuppG, hmass, hbw, hbj, hshift, hiff⟩

/-! ### 2: `SO(3)` Haar measure, Archimedes projection law, and Newton shell theorem -/
private instance instSC_SO3 : SecondCountableTopology SO3 :=
  have h : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))
  @TopologicalSpace.Subtype.secondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) _ _ h
private lemma rot_one (v : Vec3) : rotVec 1 v = v := by
  ext i; simp [rotVec]
private lemma rot_mul (g h : SO3) (v : Vec3) : rotVec (g * h) v = rotVec g (rotVec h v) := by
  ext i; simp [rotVec, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
private lemma rot_invL (g : SO3) (v : Vec3) : rotVec g⁻¹ (rotVec g v) = v := by
  rw [← rot_mul, inv_mul_cancel, rot_one]
private lemma rot_invR (g : SO3) (v : Vec3) : rotVec g (rotVec g⁻¹ v) = v := by
  rw [← rot_mul, mul_inv_cancel, rot_one]
private lemma so3_trMul (g : SO3) :
    (g : Matrix (Fin 3) (Fin 3) ℝ).transpose * (g : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
  g.2.1.1
private lemma rot_inn (g : SO3) (u v : Vec3) : inner ℝ (rotVec g u) (rotVec g v) = inner ℝ u v := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := g; have hAtA : A.transpose * A = 1 := so3_trMul g
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, rotVec,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    hAtA, Matrix.one_mulVec]
private lemma rNm (g : SO3) (v : Vec3) : ‖rotVec g v‖ = ‖v‖ := by
  have hsq : ‖rotVec g v‖ ^ 2 = ‖v‖ ^ 2 := by rw [← isn, ← isn, rot_inn]
  rw [← sqrt_sq (norm_nonneg (rotVec g v)), ← sqrt_sq (norm_nonneg v), hsq]
private lemma rot_add (g : SO3) (u v : Vec3) : rotVec g (u + v) = rotVec g u + rotVec g v :=
  map_add (toEuclideanLin (g : Matrix (Fin 3) (Fin 3) ℝ)) u v
private lemma rot_sub (g : SO3) (u v : Vec3) : rotVec g (u - v) = rotVec g u - rotVec g v :=
  map_sub (toEuclideanLin (g : Matrix (Fin 3) (Fin 3) ℝ)) u v
private lemma rot_smul (g : SO3) (a : ℝ) (v : Vec3) : rotVec g (a • v) = a • rotVec g v :=
  map_smul (toEuclideanLin (g : Matrix (Fin 3) (Fin 3) ℝ)) a v
private lemma rot_neg (g : SO3) (v : Vec3) : rotVec g (-v) = -rotVec g v :=
  map_neg (toEuclideanLin (g : Matrix (Fin 3) (Fin 3) ℝ)) v
private lemma rot_zero (g : SO3) : rotVec g 0 = 0 :=
  map_zero (toEuclideanLin (g : Matrix (Fin 3) (Fin 3) ℝ))
private lemma rot_adj (g : SO3) (u v : Vec3) :
    inner ℝ (rotVec g u) v = inner ℝ u (rotVec g⁻¹ v) := by
  rw [← rot_inn g⁻¹ (rotVec g u) v, rot_invL]
private noncomputable def rotLIE (g : SO3) : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toFun := rotVec g
  invFun := rotVec g⁻¹
  left_inv := rot_invL g
  right_inv := rot_invR g
  map_add' := rot_add g
  map_smul' := rot_smul g
  norm_map' := rNm g
private lemma mp_rot (g : SO3) : MeasurePreserving (rotVec g) volume volume :=
  (rotLIE g).measurePreserving
private lemma cont_rot : Continuous (fun p : SO3 × Vec3 => rotVec p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  change Continuous (fun p : SO3 × Vec3 =>
    ∑ j : Fin 3, (p.1 : Matrix (Fin 3) (Fin 3) ℝ) i j * p.2.ofLp j)
  refine continuous_finsetSum _ fun j _ => ?_
  have hsub : Continuous (fun p : SO3 × Vec3 => (p.1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hrow : Continuous (fun p : SO3 × Vec3 => (p.1 : Matrix (Fin 3) (Fin 3) ℝ) i) :=
    (continuous_apply i).comp hsub
  have h1 : Continuous (fun p : SO3 × Vec3 => (p.1 : Matrix (Fin 3) (Fin 3) ℝ) i j) :=
    (continuous_apply j).comp hrow
  have h2 : Continuous (fun p : SO3 × Vec3 => p.2.ofLp j) :=
    (cAp j).comp continuous_snd
  exact h1.mul h2
private lemma cRL (v : Vec3) : Continuous (fun g : SO3 => rotVec g v) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  change Continuous (fun g : SO3 => ∑ j : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℝ) i j * v.ofLp j)
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  have hr : Continuous (fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) i) :=
    (continuous_apply i).comp continuous_subtype_val
  have he : Continuous (fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) i j) :=
    (continuous_apply j).comp hr
  exact cMul he continuous_const
private lemma cont_rotR (g : SO3) : Continuous (fun v : Vec3 => rotVec g v) :=
  (Matrix.toLpLin 2 2 (g : Matrix (Fin 3) (Fin 3) ℝ)).continuous_of_finiteDimensional
private lemma so3_abs1 (g : SO3) (i j : Fin 3) :
    |(g : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 := by
  have h := congr_fun (congr_fun (so3_trMul g) j) j
  simp only [mul_apply, transpose_apply, Matrix.one_apply_eq, sum_univ_three] at h
  have hsq : ((g : Matrix (Fin 3) (Fin 3) ℝ) i j) ^ 2 ≤ 1 := by
    have h0 := s0n ((g : Matrix (Fin 3) (Fin 3) ℝ) 0 j)
    have h1 := s0n ((g : Matrix (Fin 3) (Fin 3) ℝ) 1 j)
    have h2 := s0n ((g : Matrix (Fin 3) (Fin 3) ℝ) 2 j)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, isValue] <;> linarith
  simpa only [sqrt_sq_eq_abs, sqrt_one] using sqrt_le_sqrt hsq
private lemma cpt_so3 : IsCompact ((specialOrthogonalGroup (Fin 3) ℝ :
      Set (Matrix (Fin 3) (Fin 3) ℝ))) := by
  have hclosed : IsClosed ((specialOrthogonalGroup (Fin 3) ℝ :
      Set (Matrix (Fin 3) (Fin 3) ℝ))) := by
    have heq : ((specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))) =
        {A | A.transpose * A = 1 ∧ A * A.transpose = 1 ∧ A.det = 1} := by
      ext A; exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq]
    have hc1 : IsClosed {A : Matrix (Fin 3) (Fin 3) ℝ | A.transpose * A = 1} :=
      isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
    have hc2 : IsClosed {A : Matrix (Fin 3) (Fin 3) ℝ | A * A.transpose = 1} :=
      isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
    have hc3 : IsClosed {A : Matrix (Fin 3) (Fin 3) ℝ | A.det = 1} :=
      isClosed_eq continuous_id.matrix_det continuous_const
    exact hc1.inter (hc2.inter hc3)
  have hsub : ((specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))) ⊆
      Set.pi univ (fun _ : Fin 3 => Set.pi univ (fun _ : Fin 3 => Icc (-1 : ℝ) 1)) := by
    intro A hA i _ j _; exact abs_le.mp (so3_abs1 ⟨A, hA⟩ i j)
  have hbox : IsCompact (Set.pi univ
        (fun _ : Fin 3 => Set.pi univ (fun _ : Fin 3 => Icc (-1 : ℝ) 1))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  exact hbox.of_isClosed_subset hclosed hsub
private instance instCS_SO3 : CompactSpace SO3 := isCompact_iff_compactSpace.mp cpt_so3
private instance instTG_SO3 : IsTopologicalGroup SO3 where
  continuous_mul := Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul
        (continuous_subtype_val.comp continuous_snd))
      fun p => (p.1 * p.2).2
  continuous_inv := Continuous.subtype_mk continuous_subtype_val.matrix_transpose fun g => g⁻¹.2
private lemma iSO3 [MeasurableSpace SO3] [BorelSpace SO3] {mu : Measure SO3}
    [IsFiniteMeasure mu] {f : SO3 → ℝ} (hf : Continuous f) : Integrable f mu :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)
private lemma iSO3V [MeasurableSpace SO3] [BorelSpace SO3] {mu : Measure SO3}
    [IsFiniteMeasure mu] {f : SO3 → Vec3} (hf : Continuous f) : Integrable f mu :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)
private lemma so3_ex :
    let _ : MeasurableSpace SO3 := borel SO3
    ∃ mu : Measure SO3, mu.IsHaarMeasure ∧ IsProbabilityMeasure mu := by
  let _ : MeasurableSpace SO3 := borel SO3; have : BorelSpace SO3 := ⟨rfl⟩
  exact ⟨Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts SO3),
    Measure.isHaarMeasure_haarMeasure _, ⟨Measure.haarMeasure_self⟩⟩
private lemma so3_uniq [MeasurableSpace SO3] [BorelSpace SO3] (mu nu : Measure SO3)
    [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    [nu.IsHaarMeasure] [IsProbabilityMeasure nu] :
    mu = nu := by
  have heq : mu = Measure.haarScalarFactor mu nu • nu :=
    Measure.isMulLeftInvariant_eq_smul_of_regular mu nu
  have huniv := congr_arg (fun m : Measure SO3 => m univ) heq
  simp only [MeasureTheory.measure_univ, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
  have hc : Measure.haarScalarFactor mu nu = 1 := by exact_mod_cast huniv.symm
  rw [heq, hc, one_smul]
private lemma so3_mulR [MeasurableSpace SO3] [BorelSpace SO3] (mu : Measure SO3)
    [mu.IsHaarMeasure] [IsProbabilityMeasure mu] (h : SO3) :
    mu.map (fun g : SO3 => g * h) = mu := by
  let nu : Measure SO3 := mu.map (fun g : SO3 => g * h)
  have hmeas : Measurable (fun g : SO3 => g * h) := (continuous_mul_const h).measurable
  have : Measure.IsMulLeftInvariant nu := by
    refine ⟨fun k => ?_⟩
    rw [Measure.map_map (continuous_const_mul k).measurable hmeas]
    have hcomp : ((fun x : SO3 => k * x) ∘ fun g : SO3 => g * h) =
        ((fun g : SO3 => g * h) ∘ fun x : SO3 => k * x) := by
      ext g; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hmeas (continuous_const_mul k).measurable,
      map_mul_left_eq_self mu k]
  have : IsProbabilityMeasure nu :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
          MeasureTheory.measure_univ]⟩
  have : Measure.IsOpenPosMeasure nu := by
    refine ⟨fun U hU hne => ?_⟩
    rw [Measure.map_apply hmeas hU.measurableSet]
    exact (hU.preimage (continuous_mul_const h)).measure_ne_zero mu
      (let ⟨y, hy⟩ := hne; ⟨y * h⁻¹, by simpa [mul_assoc] using hy⟩)
  have : nu.IsHaarMeasure := {}; exact so3_uniq nu mu
private lemma so3_invM [MeasurableSpace SO3] [BorelSpace SO3] (mu : Measure SO3)
    [mu.IsHaarMeasure] [IsProbabilityMeasure mu] :
    mu.map (fun g : SO3 => g⁻¹) = mu := by
  let nu : Measure SO3 := mu.map (fun g : SO3 => g⁻¹)
  have hmeas : Measurable (fun g : SO3 => g⁻¹) := continuous_inv.measurable
  have : Measure.IsMulLeftInvariant nu := by
    refine ⟨fun k => ?_⟩
    rw [Measure.map_map (continuous_const_mul k).measurable hmeas]
    have hcomp : ((fun x : SO3 => k * x) ∘ fun g : SO3 => g⁻¹) =
        ((fun g : SO3 => g⁻¹) ∘ fun x : SO3 => x * k⁻¹) := by
      ext g; simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map hmeas (continuous_mul_const k⁻¹).measurable, so3_mulR mu k⁻¹]
  have : IsProbabilityMeasure nu :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
          MeasureTheory.measure_univ]⟩
  have : Measure.IsOpenPosMeasure nu := by
    refine ⟨fun U hU hne => ?_⟩
    rw [Measure.map_apply hmeas hU.measurableSet]
    exact (hU.preimage continuous_inv).measure_ne_zero mu
      (let ⟨y, hy⟩ := hne; ⟨y⁻¹, by simpa using hy⟩)
  have : nu.IsHaarMeasure := {}; exact so3_uniq nu mu
private noncomputable def crV (u v : Vec3) : Vec3 :=
  v3M (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)
private noncomputable def mkSO3 (u v w : Vec3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : w = crV u v)
    (huv : inner ℝ u v = 0) : SO3 := by
  refine ⟨Matrix.of (fun i j : Fin 3 => match j with
    | 0 => u i
    | 1 => v i
    | 2 => w i), ?_⟩
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by have := nsq_v3 u; rw [hu] at this; linarith
  have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by have := nsq_v3 v; rw [hv] at this; linarith
  have huv0 : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by have := inV3 u v; linarith
  have hw0 : w 0 = u 1 * v 2 - u 2 * v 1 := by simp [hw, crV, v3M]
  have hw1 : w 1 = u 2 * v 0 - u 0 * v 2 := by simp [hw, crV, v3M]
  have hw2 : w 2 = u 0 * v 1 - u 1 * v 0 := by simp [hw, crV, v3M]
  have hAtA : (Matrix.of fun i j : Fin 3 =>
      match j with | 0 => u i | 1 => v i | 2 => w i).transpose *
      (Matrix.of fun i j : Fin 3 =>
      match j with | 0 => u i | 1 => v i | 2 => w i) = 1 := by
    ext i j; simp only [mul_apply, transpose_apply, Matrix.of_apply, sum_univ_three, one_apply]
    have hlag : (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 +
        (u 0 * v 1 - u 1 * v 0) ^ 2 = 1 := by
      calc (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2
          = (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
              (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 := by ring
        _ = 1 := by rw [hu2, hv2, huv0]; norm_num
    fin_cases i <;> fin_cases j <;> dsimp
    · linarith [sq (u 0), sq (u 1), sq (u 2), hu2]
    · exact huv0
    · rw [hw0, hw1, hw2]; ring
    · linarith [huv0]
    · linarith [sq (v 0), sq (v 1), sq (v 2), hv2]
    · rw [hw0, hw1, hw2]; ring
    · rw [hw0, hw1, hw2]; ring
    · rw [hw0, hw1, hw2]; ring
    · rw [hw0, hw1, hw2]
      linarith [sq (u 1 * v 2 - u 2 * v 1), sq (u 2 * v 0 - u 0 * v 2),
        sq (u 0 * v 1 - u 1 * v 0), hlag]
  refine ⟨⟨hAtA, mul_eq_one_comm.mpr hAtA⟩, ?_⟩
  change Matrix.det (Matrix.of fun i j : Fin 3 =>
    match j with | 0 => u i | 1 => v i | 2 => w i) = (1 : ℝ)
  rw [det_fin_three]; simp only [Matrix.of_apply, hw0, hw1, hw2]
  trans (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
      (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2
  · ring
  · rw [hu2, hv2, huv0]; norm_num
private lemma exi_uni (w : Vec3) : ∃ u : Vec3, ‖u‖ = 1 ∧ inner ℝ w u = 0 := by
  by_cases h01 : w 0 = 0 ∧ w 1 = 0
  · refine ⟨eBs 0, eBasis_norm 0, ?_⟩
    rw [inV3]; simp [eBs, h01.1]
  · let r : ℝ := sqrt (w 0 ^ 2 + w 1 ^ 2)
    have hr2 : 0 < w 0 ^ 2 + w 1 ^ 2 := by
      by_cases h0 : w 0 = 0
      · have h1 : w 1 ≠ 0 := fun h => h01 ⟨h0, h⟩; positivity
      · positivity
    have hr : 0 < r := sqrt_pos.mpr hr2; refine ⟨v3M (-w 1 / r) (w 0 / r) 0, ?_, ?_⟩
    · have hns : ‖v3M (-w 1 / r) (w 0 / r) 0‖ ^ 2 = 1 := by
        rw [nsq_v3]; simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val]
        have hrsq : r ^ 2 = w 0 ^ 2 + w 1 ^ 2 := sq_sqrt (hr2.le)
        field_simp [hr.ne']; linarith
      simpa only [sqrt_sq (norm_nonneg _), sqrt_one] using congr_arg sqrt hns
    · rw [inV3]; simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val]; ring
private lemma so3_map2 (w : Vec3) (hw : ‖w‖ = 1) : ∃ g : SO3, rotVec g (eBs 2) = w := by
  obtain ⟨u, hu, hwu⟩ := exi_uni w; let v : Vec3 := crV w u
  have hw2 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by have := nsq_v3 w; rw [hw] at this; linarith
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by have := nsq_v3 u; rw [hu] at this; linarith
  have hwu0 : w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0 := by have := inV3 w u; linarith
  have hv0 : v 0 = w 1 * u 2 - w 2 * u 1 := rfl; have hv1 : v 1 = w 2 * u 0 - w 0 * u 2 := rfl
  have hv2 : v 2 = w 0 * u 1 - w 1 * u 0 := rfl
  have hv : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      have hl : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) *
          (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) - (w 0 * u 0 + w 1 * u 1 + w 2 * u 2) ^ 2 := by
        simp only [hv0, hv1, hv2]; ring
      rw [nsq_v3, hl, hw2, hu2, hwu0]; ring
    simpa only [sqrt_sq (norm_nonneg v), sqrt_one] using congr_arg sqrt hsq
  have huv : inner ℝ u v = 0 := by rw [inV3, hv0, hv1, hv2]; ring
  have hhr : w = crV u v := by
    ext i
    have h0 : w 0 = u 1 * v 2 - u 2 * v 1 := by
      rw [hv1, hv2]
      calc w 0 = w 0 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) -
              u 0 * (w 0 * u 0 + w 1 * u 1 + w 2 * u 2) := by
            rw [hu2, hwu0]; ring
        _ = u 1 * (w 0 * u 1 - w 1 * u 0) - u 2 * (w 2 * u 0 - w 0 * u 2) := by ring
    have h1 : w 1 = u 2 * v 0 - u 0 * v 2 := by
      rw [hv0, hv2]
      calc w 1 = w 1 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) -
              u 1 * (w 0 * u 0 + w 1 * u 1 + w 2 * u 2) := by
            rw [hu2, hwu0]; ring
        _ = u 2 * (w 1 * u 2 - w 2 * u 1) - u 0 * (w 0 * u 1 - w 1 * u 0) := by ring
    have h2 : w 2 = u 0 * v 1 - u 1 * v 0 := by
      rw [hv0, hv1]
      calc w 2 = w 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) -
              u 2 * (w 0 * u 0 + w 1 * u 1 + w 2 * u 2) := by
            rw [hu2, hwu0]; ring
        _ = u 0 * (w 2 * u 0 - w 0 * u 2) - u 1 * (w 1 * u 2 - w 2 * u 1) := by ring
    fin_cases i <;> simpa [crV, v3M]
  let g : SO3 := mkSO3 u v w hu hv hhr huv; refine ⟨g, ?_⟩
  ext i; simp [rotVec, g, mkSO3, eBs]
private lemma so3_sph (u v : Vec3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ∃ g : SO3, rotVec g u = v := by
  obtain ⟨g1, rfl⟩ := so3_map2 u hu; obtain ⟨g2, rfl⟩ := so3_map2 v hv
  exact ⟨g2 * g1⁻¹, by rw [rot_mul, rot_invL]⟩
private lemma so3_half (e : Vec3) (he : ‖e‖ = 1) : ∃ h : SO3, rotVec h e = e ∧
      ∀ v : Vec3, rotVec h v = ((2 * inner ℝ v e) • e) - v := by
  obtain ⟨g, rfl⟩ := so3_map2 e he
  let r0 : SO3 := by
    refine ⟨!![(-1 : ℝ), 0, 0; 0, -1, 0; 0, 0, 1], ?_⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, sum_univ_three]
    · simp [det_fin_three]
  have hfD : rotVec r0 (eBs 2) = eBs 2 := by ext i; fin_cases i <;> simp [rotVec, r0, eBs]
  have heH : ∀ w : Vec3, rotVec r0 w = (2 * inner ℝ w (eBs 2)) • eBs 2 - w := by
    intro w
    have hin : inner ℝ w (eBs 2) = w 2 := by rw [inV3]; simp [eBs]
    rw [hin]
    ext i
    fin_cases i <;> simp [rotVec, r0, eBs, Matrix.vecHead, Matrix.vecTail, two_mul]
  refine ⟨g * r0 * g⁻¹, ?_, fun v => ?_⟩
  · rw [mul_assoc, rot_mul, rot_mul, rot_invL, hfD]
  · have hadj : inner ℝ (rotVec g⁻¹ v) (eBs 2) = inner ℝ v (rotVec g (eBs 2)) := by
      simpa using rot_adj g⁻¹ v (eBs 2)
    rw [mul_assoc, rot_mul, rot_mul, heH (rotVec g⁻¹ v), rot_sub, rot_smul, rot_invR, hadj]
private noncomputable def v3Cyl : Vec3 ≃ᵐ (ℝ × ℝ) × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.finTwoArrow (α := ℝ))).trans MeasurableEquiv.prodComm))
private lemma mp_cyl : MeasurePreserving v3Cyl volume volume := by
  refine (PiLp.volume_preserving_ofLp (Fin 3)).trans ?_
  refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans ?_
  refine ((MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ)).trans
    Measure.measurePreserving_swap
private lemma vec_sym (p : (ℝ × ℝ) × ℝ) : v3Cyl.symm p = v3M p.1.1 p.1.2 p.2 := by
  ext i
  fin_cases i
  · change (@Fin.insertNth 2 (fun _ => ℝ) 2 p.2 ![p.1.1, p.1.2]) 0 = p.1.1; rfl
  · change (@Fin.insertNth 2 (fun _ => ℝ) 2 p.2 ![p.1.1, p.1.2]) 1 = p.1.2; rfl
  · change (@Fin.insertNth 2 (fun _ => ℝ) 2 p.2 ![p.1.1, p.1.2]) 2 = p.2; rfl
private lemma int_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Vec3 → E) (hf : Integrable f) :
    (∫ x : Vec3, f x) = ∫ z : ℝ, ∫ xy : ℝ × ℝ, f (v3M xy.1 xy.2 z) := by
  have hmp := mp_cyl.symm; rw [← hmp.integral_comp v3Cyl.symm.measurableEmbedding]
  have hint : Integrable (fun p : (ℝ × ℝ) × ℝ => f (v3Cyl.symm p)) :=
    (hmp.integrable_comp_emb v3Cyl.symm.measurableEmbedding).mpr hf
  change (∫ x : (ℝ × ℝ) × ℝ, f (v3Cyl.symm x) ∂(volume.prod volume)) = _
  rw [integral_prod_symm _ hint]; simp_rw [vec_sym]
private lemma int_r2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ × ℝ → E) :
    (∫ xy : ℝ × ℝ, f xy) = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-pi) pi,
        p.1 • f (p.1 * cos p.2, p.1 * sin p.2) := by
  rw [← integral_comp_polarCoord_symm]; simp [polarCoord_target, polarCoord_symm_apply]
private lemma so3_oBall [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    (v : Vec3) (hv : ‖v‖ = 1) (f : Vec3 → ℝ) (hf : Continuous f) :
    (∫ g : SO3, f (rotVec g v) ∂mu) = ((4 / 3 * pi : ℝ)⁻¹) •
        ∫ x in ball (0 : Vec3) 1, f (‖x‖⁻¹ • x) := by
  let B : Set Vec3 := ball (0 : Vec3) 1; let B0 : Set Vec3 := B \ {(0 : Vec3)}
  have hav : MeasurableSet B := isOpen_ball.measurableSet
  have haP : MeasurableSet B0 := hav.diff (measurableSet_singleton 0)
  have heK : volume.restrict B0 = volume.restrict B := by
    ext S hS
    dsimp only [B0]; rw [Measure.restrict_apply hS, Measure.restrict_apply hS, ← inter_sdiff_assoc,
      measure_sdiff_null (measure_singleton (0 : Vec3))]
  have hvolB : volume B = ENNReal.ofReal (4 / 3 * pi) := by
    rw [EuclideanSpace.volume_ball_fin_three]
    have hpi : 0 ≤ pi * 4 / 3 := div_nonneg (mnn pi_pos.le (n0 4)) (n0 3)
    simp [show pi * 4 / 3 = 4 / 3 * pi by ring]
  have hbU : volume B < ⊤ := by rw [hvolB]; exact ENNReal.ofReal_lt_top
  have hbM : volume B0 < ⊤ := by
    rw [show volume B0 = volume B from by
      rw [← Measure.restrict_apply_univ, heK, Measure.restrict_apply_univ]]
    exact hbU
  have : IsFiniteMeasure (volume.restrict B0) := ⟨by simpa using hbM⟩
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Vec3) 1).exists_bound_of_continuousOn hf.continuousOn
  have hbound : ∀ u : Vec3, ‖u‖ = 1 → ‖f u‖ ≤ max M 0 := fun u hu =>
    le_trans (hM u (by simpa using hu)) (le_max_left M 0)
  have hbI : ∀ x ∈ B0, ‖‖x‖⁻¹ • x‖ = 1 := fun x hx => by
    have hx0 : x ≠ 0 := hx.2
    rw [norm_smul, norm_inv, norm_norm, ic0 (norm_ne_zero_iff.mpr hx0)]
  have hah : Integrable (fun p : SO3 × Vec3 => f (rotVec p.1 (‖p.2‖⁻¹ • p.2)))
      (mu.prod (volume.restrict B0)) :=
    (integrable_const (max (max M 0) ‖f 0‖)).mono'
      (hf.measurable.comp (cont_rot.measurable.comp (measurable_fst.prodMk
        (measurable_snd.norm.inv.smul measurable_snd)))).aestronglyMeasurable
      (of_forall fun p => by
        by_cases hp : p.2 = 0
        · simp only [hp, norm_zero, inv_zero, zero_smul, rot_zero]; exact le_max_right _ _
        · refine (hbound _ ?_).trans (le_max_left _ _)
          rw [rNm, norm_smul, norm_inv, norm_norm, ic0 (norm_ne_zero_iff.mpr hp)])
  have hcL : ∀ g : SO3,
      (∫ x in B0, f (rotVec g (‖x‖⁻¹ • x))) = ∫ x in B0, f (‖x‖⁻¹ • x) := fun g => by
    have hfun : indicator B0 (fun y : Vec3 => f (rotVec g (‖y‖⁻¹ • y))) =
        (indicator B0 (fun y : Vec3 => f (‖y‖⁻¹ • y))) ∘ rotVec g := by
      funext x
      have hmem : rotVec g x ∈ B0 ↔ x ∈ B0 := by
        simp only [B0, B, mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff, rNm]
        refine and_congr_right' ⟨fun h h0 => h (by rw [h0, rot_zero]), fun h h0 => h ?_⟩
        have h1 := congr_arg (rotVec g⁻¹) h0; simpa only [rot_invL, rot_zero] using h1
      by_cases hx : x ∈ B0
      · simp only [Function.comp_apply, indicator_of_mem hx,
          indicator_of_mem (hmem.mpr hx), rNm, rot_smul]
      · simp only [Function.comp_apply, indicator_of_notMem hx, indicator_of_notMem (mt hmem.mp hx)]
    rw [← iiR haP, ← iiR haP, hfun]
    exact (mp_rot g).integral_comp (rotLIE g).toHomeomorph.measurableEmbedding _
  have haU : ∀ x ∈ B0,
      (∫ g : SO3, f (rotVec g (‖x‖⁻¹ • x)) ∂mu) = ∫ g : SO3, f (rotVec g v) ∂mu := by
    intro x hx; obtain ⟨h, hh⟩ := so3_sph v (‖x‖⁻¹ • x) hv (hbI x hx); rw [← hh]
    simp_rw [← rot_mul]; have hmap := so3_mulR mu h
    have hmp : MeasurePreserving (fun g : SO3 => g * h) mu mu :=
      ⟨(continuous_mul_const h).measurable, hmap⟩
    exact hmp.integral_comp (Homeomorph.mulRight h).measurableEmbedding
      (fun g : SO3 => f (rotVec g v))
  have hfub1 : (∫ g : SO3, (∫ x in B0, f (rotVec g (‖x‖⁻¹ • x))) ∂mu) =
        ∫ x in B0, f (‖x‖⁻¹ • x) := by
    simp_rw [hcL]; simp
  have hfub2 : (∫ x in B0, ∫ g : SO3, f (rotVec g (‖x‖⁻¹ • x)) ∂mu) =
        (4 / 3 * pi : ℝ) • ∫ g : SO3, f (rotVec g v) ∂mu := by
    rw [setIntegral_congr_fun haP (fun x hx => haU x hx), setIntegral_const]
    have hv0 : volume.real B0 = 4 / 3 * pi := by
      unfold Measure.real
      have : volume B0 = volume B := by
        rw [← Measure.restrict_apply_univ, heK, Measure.restrict_apply_univ]
      rw [this, hvolB, toReal_ofReal (by positivity)]
    rw [hv0]
  have heq : (∫ x in B0, f (‖x‖⁻¹ • x)) = (4 / 3 * pi : ℝ) • ∫ g : SO3, f (rotVec g v) ∂mu := by
    have hsw : (∫ g : SO3, (∫ x in B0, f (rotVec g (‖x‖⁻¹ • x))) ∂mu) =
        ∫ x in B0, (∫ g : SO3, f (rotVec g (‖x‖⁻¹ • x)) ∂mu) :=
      integral_integral_swap (μ := mu) (ν := volume.restrict B0)
        (f := fun g x => f (rotVec g (‖x‖⁻¹ • x))) hah
    exact hfub1.symm.trans (hsw.trans hfub2)
  rw [heK] at heq
  have hgB : (4 / 3 * pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) pi_ne_zero
  exact ((congr_arg (fun w : ℝ => (4 / 3 * pi : ℝ)⁻¹ • w) heq).trans
    (by rw [smul_smul, ic0 hgB, one_smul])).symm
private lemma ball_z {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (phi : ℝ → E) (hphi : Continuous phi) :
    (∫ x in ball (0 : Vec3) 1, phi (x 2 / ‖x‖)) =
      (2 * pi / 3 : ℝ) • ∫ t in Icc (-1 : ℝ) 1, phi t := by
  let B : Set Vec3 := ball (0 : Vec3) 1; have hav : MeasurableSet B := isOpen_ball.measurableSet
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hphi.continuousOn : ContinuousOn phi (Icc (-1 : ℝ) 1))
  let C : ℝ := max M 0; have hdf : ∀ t ∈ Icc (-1 : ℝ) 1, ‖phi t‖ ≤ C := fun t ht =>
    le_trans (hM t ht) (le_max_left M 0)
  have hdW : ∀ x : Vec3, x 2 / ‖x‖ ∈ Icc (-1 : ℝ) 1 := fun x => by
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      have habs : |x 2| ≤ ‖x‖ := by
        have := nsq_v3 x
        rw [← sqrt_sq (ann (x 2)), sq_abs, ← sqrt_sq (norm_nonneg x)]
        exact sqrt_le_sqrt (by linarith [s0n (x 0), s0n (x 1)])
      rw [mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  let g : Vec3 → E := indicator B (fun x => phi (x 2 / ‖x‖)); have hgM : Integrable g := by
    have hfin : volume B < ⊤ := MeasureTheory.measure_ball_lt_top
    have hey : AEStronglyMeasurable (fun x : Vec3 => phi (x 2 / ‖x‖)) (volume.restrict B) := by
      have hB0 : volume.restrict (B \ {0}) = volume.restrict B := by
        ext S hS; rw [Measure.restrict_apply hS, Measure.restrict_apply hS, ← inter_sdiff_assoc,
          measure_sdiff_null (measure_singleton (0 : Vec3))]
      rw [← hB0]
      have hc : ContinuousOn (fun x : Vec3 => phi (x 2 / ‖x‖)) (B \ {0}) := hphi.comp_continuousOn
          (((cAp 2).comp
            continuous_id).continuousOn.div continuousOn_id.norm
            fun x hx => norm_ne_zero_iff.mpr hx.2)
      exact hc.aestronglyMeasurable (hav.diff (measurableSet_singleton 0))
    refine IntegrableOn.integrable_indicator
      ((integrableOn_const hfin.ne (C := C)).mono' hey ?_) hav
    filter_upwards with x
    exact hdf _ (hdW x)
  rw [← integral_indicator hav, int_vec g hgM]
  have hinner : ∀ z : ℝ, z ≠ 0 → (∫ xy : ℝ × ℝ, g (v3M xy.1 xy.2 z)) = if z ∈ Ioo (-1 : ℝ) 1 then
          (2 * pi : ℝ) • ∫ s in Ioc (|z|) 1, s • phi (z / s)
        else 0 := by
    intro z hz
    by_cases hzI : z ∈ Ioo (-1 : ℝ) 1
    · rw [if_pos hzI, int_r2]; have hfi : |z| < 1 := abs_lt.mpr hzI
      have hgP : 0 < |z| := abs_pos.mpr hz; let Rz : ℝ := sqrt (1 - z ^ 2)
      have hz1 : 0 < 1 - z ^ 2 := sub_pos.mpr (by
        rw [← sq_abs z]
        exact (pow_lt_pow_left₀ (abs_lt.mpr hzI) (ann z) two_ne_zero).trans_eq (one_pow 2))
      have hch : 0 < Rz := sqrt_pos.mpr hz1; have hfz : Rz ^ 2 = 1 - z ^ 2 := sq_sqrt hz1.le
      have hcongr : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-pi) pi,
            p.1 • g (v3M (p.1 * cos p.2) (p.1 * sin p.2) z) = indicator (Ioo (0 : ℝ) Rz)
                (fun r : ℝ => r • phi (z / sqrt (r ^ 2 + z ^ 2))) p.1 := by
        rintro ⟨r, th⟩ ⟨hr, _⟩; have haL : 0 < r := hr
        have hnorm : ‖v3M (r * cos th) (r * sin th) z‖ = sqrt (r ^ 2 + z ^ 2) := by
          rw [← sqrt_sq (norm_nonneg _), nsq_v3]; congr 1
          simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val]
          linear_combination r ^ 2 * (sin_sq_add_cos_sq th)
        have hmem : v3M (r * cos th) (r * sin th) z ∈ B ↔ r < Rz := by
          rw [mem_ball, dist_zero_right, hnorm]
          constructor
          · intro hlt
            have hsq : r ^ 2 + z ^ 2 < 1 := by
              rw [← sq_sqrt (add_nonneg (s0n r) (s0n z))]
              exact (pow_lt_pow_left₀ hlt (sqrt_nonneg _) two_ne_zero).trans_eq (one_pow 2)
            rw [← sqrt_sq haL.le, ← sqrt_sq hch.le]; exact sqrt_lt_sqrt (s0n r) (by linarith)
          · intro hlt
            have : r ^ 2 + z ^ 2 < 1 := by
              have := pow_lt_pow_left₀ hlt haL.le two_ne_zero; linarith
            calc sqrt (r ^ 2 + z ^ 2) < sqrt 1 := sqrt_lt_sqrt (by positivity) this
              _ = 1 := sqrt_one
        by_cases hlt : r < Rz
        · have hmB : v3M (r * cos th) (r * sin th) z ∈ B := hmem.mpr hlt
          have hI : r ∈ Ioo (0 : ℝ) Rz := ⟨haL, hlt⟩; rw [indicator_of_mem hI]
          simp only [g, indicator_of_mem hmB, hnorm]; rfl
        · have hmB : v3M (r * cos th) (r * sin th) z ∉ B := fun h => hlt (hmem.mp h)
          simp [g, hmB, mem_Ioo, hlt]
      rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr]
      have hpSp : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-pi) pi, indicator (Ioo (0 : ℝ) Rz)
              (fun r : ℝ => r • phi (z / sqrt (r ^ 2 + z ^ 2))) p.1) =
            (2 * pi : ℝ) • ∫ r in Ioo (0 : ℝ) Rz, r • phi (z / sqrt (r ^ 2 + z ^ 2)) := by
        change (∫ p : ℝ × ℝ, indicator (Ioo (0 : ℝ) Rz)
              (fun r : ℝ => r • phi (z / sqrt (r ^ 2 + z ^ 2))) p.1
            ∂(volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-pi) pi)) = _
        rw [← Measure.prod_restrict, integral_prod _ ?_]
        · have hth : ∀ r : ℝ, (∫ _ in Ioo (-pi) pi, indicator (Ioo (0 : ℝ) Rz)
                  (fun u : ℝ => u • phi (z / sqrt (u ^ 2 + z ^ 2))) r) =
                (2 * pi : ℝ) • indicator (Ioo (0 : ℝ) Rz)
                    (fun u : ℝ => u • phi (z / sqrt (u ^ 2 + z ^ 2))) r := by
            intro r; rw [setIntegral_const, volume_real_Ioo,
              show pi - -pi = 2 * pi by ring, max_eq_left (by positivity)]
          simp_rw [hth]; rw [integral_smul]; congr 1
          rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_left.mpr (fun u hu => hu.1)]
        · let fr : ℝ → E := indicator (Ioo (0 : ℝ) Rz)
              (fun u : ℝ => u • phi (z / sqrt (u ^ 2 + z ^ 2)))
          have heU : Integrable fr (volume.restrict (Ioi (0 : ℝ))) := by
            have hctR : ContinuousOn (fun u : ℝ => u • phi (z / sqrt (u ^ 2 + z ^ 2)))
                (Icc (0 : ℝ) Rz) :=
              continuousOn_id.smul (hphi.comp_continuousOn (continuousOn_const.div
                  (((continuousOn_id.pow 2).add continuousOn_const).sqrt)
                  fun u _ => ne_of_gt (sqrt_pos.mpr (by positivity))))
            have hi : IntegrableOn (fun u : ℝ => u • phi (z / sqrt (u ^ 2 + z ^ 2))) (Ioo 0 Rz) :=
              (hctR.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
            exact (hi.integrable_indicator measurableSet_Ioo).restrict
          have hhd : IsFiniteMeasure (volume.restrict (Ioo (-pi) pi)) :=
            ⟨by simp [Real.volume_Ioo]⟩
          simpa using heU.comp_fst (volume.restrict (Ioo (-pi) pi))
      rw [hpSp]; congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le (hch.le), ← integral_of_le (hfi.le)]
      let sqMap : ℝ → ℝ := fun r => sqrt (r ^ 2 + z ^ 2)
      have hderiv : ∀ r ∈ uIcc (0 : ℝ) Rz, HasDerivAt sqMap (r / sqMap r) r := by
        intro r _
        have hpos : 0 < r ^ 2 + z ^ 2 := by positivity
        have hd1 : HasDerivAt (fun u : ℝ => u ^ 2 + z ^ 2) (2 * r) r := by
          simpa using (hasDerivAt_pow 2 r).add_const (z ^ 2)
        convert hd1.sqrt (hpos.ne') using 1
        simp only [sqMap]; ring
      have hctD : ContinuousOn (fun r : ℝ => r / sqMap r) (uIcc (0 : ℝ) Rz) :=
        continuousOn_id.div (((continuousOn_id.pow 2).add continuousOn_const).sqrt)
          fun r _ => ne_of_gt (sqrt_pos.mpr (by positivity))
      have hctS : ContinuousOn (fun s : ℝ => s • phi (z / s)) (sqMap '' uIcc (0 : ℝ) Rz) := by
        refine continuousOn_id.smul (hphi.comp_continuousOn
          (continuousOn_const.div continuousOn_id ?_))
        rintro _ ⟨r, _, rfl⟩
        exact ne_of_gt (sqrt_pos.mpr (by positivity))
      have hsub := intervalIntegral.integral_deriv_smul_comp' (E := E) hderiv hctD hctS
      have h0 : sqMap 0 = |z| := by simp [sqMap, sqrt_sq_eq_abs]
      have h1 : sqMap Rz = 1 := by simp [sqMap, hfz]
      rw [h0, h1] at hsub; rw [← hsub]; refine intervalIntegral.integral_congr fun r _ => ?_
      have hhf : sqMap r ≠ 0 := ne_of_gt (sqrt_pos.mpr (by positivity))
      dsimp only [Function.comp]; rw [smul_smul, div_mul_cancel₀ _ hhf]
    · rw [if_neg hzI]
      have hzero : ∀ xy : ℝ × ℝ, g (v3M xy.1 xy.2 z) = 0 := fun xy => by
        have hnot : v3M xy.1 xy.2 z ∉ B := by
          rw [mem_ball, dist_zero_right]
          intro hlt; have hns := nsq_v3 (v3M xy.1 xy.2 z)
          simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val] at hns
          have hz2 : 1 ≤ z ^ 2 := by
            by_contra h
            have hlt1 : |z| < 1 := by
              rw [← sqrt_sq_eq_abs, ← sqrt_one]; exact sqrt_lt_sqrt (s0n z) (by linarith)
            exact hzI (abs_lt.mp hlt1)
          change ‖v3M xy.1 xy.2 z‖ ^ 2 = _ at hns
          have := (pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero).trans_eq (one_pow 2)
          linarith [s0n xy.1, s0n xy.2]
        simp [g, hnot]
      simp [hzero]
  have hae : (fun z : ℝ => ∫ xy : ℝ × ℝ, g (v3M xy.1 xy.2 z)) =ᵐ[volume]
      indicator (Ioo (-1 : ℝ) 1)
        (fun z : ℝ => (2 * pi : ℝ) • ∫ s in Ioc (|z|) 1, s • phi (z / s)) := by
    have h0 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ MeasureTheory.ae volume :=
      MeasureTheory.mem_ae_iff.mpr (by simp)
    filter_upwards [h0] with z hz
    rw [hinner z hz]
    by_cases hzI : z ∈ Ioo (-1 : ℝ) 1 <;> simp [hzI]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo, integral_smul]
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1 ∧ p.2 ∈ Ioc (|p.1|) 1}
  have hbh : MeasurableSet T := by
    have h1 : MeasurableSet {p : ℝ × ℝ | -1 < p.1 ∧ p.1 < 1} :=
      (isOpen_lt continuous_const continuous_fst).measurableSet.inter
        (isOpen_lt continuous_fst continuous_const).measurableSet
    have h2 : MeasurableSet {p : ℝ × ℝ | |p.1| < p.2 ∧ p.2 ≤ 1} :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd continuous_const).measurableSet
    exact h1.inter h2
  let hfun : ℝ × ℝ → E := indicator T (fun p => p.2 • phi (p.1 / p.2))
  have hgJ : Integrable hfun (volume.prod volume) := by
    let box : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    have hsub : T ⊆ box := fun p hp =>
      ⟨Set.Ioo_subset_Icc_self hp.1, ⟨le_trans (ann _) hp.2.1.le, hp.2.2⟩⟩
    have hdP : (volume.prod volume) box < ⊤ := by
      rw [Measure.prod_prod, volume_Icc, volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hgH : (volume.prod volume) T < ⊤ := lt_of_le_of_lt (MeasureTheory.measure_mono hsub) hdP
    have hcontT : ContinuousOn (fun p : ℝ × ℝ => p.2 • phi (p.1 / p.2)) T :=
      continuousOn_snd.smul (hphi.comp_continuousOn (continuousOn_fst.div continuousOn_snd
          fun p hp => ne_of_gt (lt_of_le_of_lt (ann _) hp.2.1)))
    refine IntegrableOn.integrable_indicator ((integrableOn_const hgH.ne (C := C)).mono'
        (hcontT.aestronglyMeasurable hbh) ?_) hbh
    rw [ae_restrict_iff' hbh]
    filter_upwards with p hp
    have hdr : 0 < p.2 := lt_of_le_of_lt (ann _) hp.2.1
    rw [norm_smul, norm_eq_abs, abs_of_pos hdr]
    have hmem : p.1 / p.2 ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ hdr, div_le_iff₀ hdr]; have := abs_lt.mp hp.2.1
      exact ⟨by linarith, by linarith⟩
    calc p.2 * ‖phi (p.1 / p.2)‖ ≤ 1 * C :=
          mul_le_mul hp.2.2 (hdf _ hmem) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have hlhs : (∫ z in Ioo (-1 : ℝ) 1, ∫ s in Ioc (|z|) 1, s • phi (z / s)) =
        ∫ z : ℝ, ∫ s : ℝ, hfun (z, s) := by
    rw [← integral_indicator measurableSet_Ioo]; congr 1; ext z
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hz, ← integral_indicator measurableSet_Ioc]; congr 1; ext s
      by_cases hs : s ∈ Ioc (|z|) 1
      · have hm : (z, s) ∈ T := ⟨hz, hs⟩; rw [indicator_of_mem hs]
        exact (indicator_of_mem hm (fun p : ℝ × ℝ => p.2 • phi (p.1 / p.2))).symm
      · have hm : (z, s) ∉ T := fun h => hs h.2; rw [indicator_of_notMem hs]
        exact (indicator_of_notMem hm (fun p : ℝ × ℝ => p.2 • phi (p.1 / p.2))).symm
    · rw [indicator_of_notMem hz]
      have h0s : (fun s : ℝ => hfun (z, s)) = 0 := by
        ext s; have hm : (z, s) ∉ T := fun h => hz h.1; exact indicator_of_notMem hm _
      simp [h0s]
  have hrhs : (∫ s : ℝ, ∫ z : ℝ, hfun (z, s)) = (1 / 3 : ℝ) • ∫ t in Icc (-1 : ℝ) 1, phi t := by
    have heW : ∀ s : ℝ, (∫ z : ℝ, hfun (z, s)) = indicator (Ioc (0 : ℝ) 1)
            (fun u : ℝ => (u ^ 2) • ∫ t in Icc (-1 : ℝ) 1, phi t) s := by
      intro s
      by_cases hs : s ∈ Ioc (0 : ℝ) 1
      · rw [indicator_of_mem hs]
        have hslice : (fun z : ℝ => hfun (z, s)) =
            indicator (Ioo (-s) s) (fun z : ℝ => s • phi (z / s)) := by
          ext z
          have htiff : (z, s) ∈ T ↔ z ∈ Ioo (-s) s := by
            simp only [T, Set.mem_ofPred, mem_Ioo, mem_Ioc, abs_lt]
            constructor
            · rintro ⟨_, ⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith [hs.2], by linarith [hs.2]⟩, ⟨h1, h2⟩, hs.2⟩
          by_cases hz : z ∈ Ioo (-s) s
          · simp [hfun, htiff.mpr hz, hz]
          · have hnot : (z, s) ∉ T := fun h => hz (htiff.mp h); simp [hfun, hnot, hz]
        rw [hslice, integral_indicator measurableSet_Ioo,
          integral_smul, ← integral_Ioc_eq_integral_Ioo,
          ← integral_of_le (by linarith [hs.1] : -s ≤ s)]
        rw [intervalIntegral.integral_comp_div (fun t : ℝ => phi t) hs.1.ne',
          neg_div, div_self hs.1.ne',
          integral_of_le (by linarith : (-1 : ℝ) ≤ 1),
          ← integral_Icc_eq_integral_Ioc, smul_smul, sq]
      · rw [indicator_of_notMem hs]
        have hslice : (fun z : ℝ => hfun (z, s)) = 0 := by
          ext z; have hnot : (z, s) ∉ T := fun h => hs ⟨lt_of_le_of_lt (ann z) h.2.1, h.2.2⟩
          simp [hfun, hnot]
        simp [hslice]
    simp_rw [heW]
    rw [integral_indicator measurableSet_Ioc, integral_smul_const, ← integral_of_le zero_le_one]
    have hpow : (∫ u : ℝ in (0 : ℝ)..1, u ^ 2) = 1 / 3 := by
      have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
        intro u _; simpa using (hasDerivAt_pow 3 u).div_const 3
      rw [integral_eq_sub_of_hasDerivAt hd ((continuous_pow 2).intervalIntegrable _ _)]; norm_num
    rw [hpow]
  have heX := integral_integral_swap (f := fun z s : ℝ => hfun (z, s)) hgJ
  rw [hlhs, heX, hrhs, smul_smul]; congr 1; ring
private lemma sAr [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    (v e : Vec3) (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (phi : ℝ → ℝ) (hphi : Continuous phi) :
    (∫ g : SO3, phi (inner ℝ (rotVec g v) e) ∂mu) = (1 / 2 : ℝ) • ∫ t in Icc (-1 : ℝ) 1, phi t := by
  obtain ⟨h, rfl⟩ := so3_map2 e he
  have hstep : (fun g : SO3 => phi (inner ℝ (rotVec g v) (rotVec h (eBs 2)))) =
      fun g : SO3 => phi (inner ℝ (rotVec (h⁻¹ * g) v) (eBs 2)) := by
    ext g; rw [← rot_inn h⁻¹, rot_invL, rot_mul]
  rw [hstep]
  have hmp : MeasurePreserving (fun g : SO3 => h⁻¹ * g) mu mu :=
    ⟨(continuous_const_mul h⁻¹).measurable, map_mul_left_eq_self mu h⁻¹⟩
  rw [hmp.integral_comp (Homeomorph.mulLeft h⁻¹).measurableEmbedding
    (fun g : SO3 => phi (inner ℝ (rotVec g v) (eBs 2)))]
  have heG : Continuous (fun u : Vec3 => phi (inner ℝ u (eBs 2))) :=
    hphi.comp (continuous_id.inner continuous_const)
  rw [so3_oBall mu v hv _ heG]
  have hin : ∀ x : Vec3, inner ℝ (‖x‖⁻¹ • x) (eBs 2) = x 2 / ‖x‖ := fun x => by
    rw [isl, inV3]; simp [eBs, div_eq_inv_mul]
  simp_rw [hin]; rw [ball_z phi hphi, smul_smul]; congr 1; field_simp [pi_ne_zero]; ring
private lemma icc_pow (k : ℕ) : (1 / 2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1, t ^ k) =
      if Even k then 1 / ((k : ℝ) + 1) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← integral_of_le (by linarith : (-1 : ℝ) ≤ 1)]
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x ^ (k + 1) / ((k : ℝ) + 1)) (t ^ k) t := by
    intro t _
    have hne : (k : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos k).ne'
    have h1 := (hasDerivAt_pow (k + 1) t).div_const ((k : ℝ) + 1)
    have h2 : ((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1) / ((k : ℝ) + 1) = t ^ k := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hne]
    rwa [h2] at h1
  rw [integral_eq_sub_of_hasDerivAt hd ((continuous_pow k).intervalIntegrable _ _)]
  by_cases hk : Even k
  · rw [if_pos hk]; obtain ⟨m, rfl⟩ := hk
    have hneg : (-1 : ℝ) ^ (m + m + 1) = -1 := by
      rw [show m + m + 1 = 2 * m + 1 by omega]; exact Odd.neg_one_pow ⟨m, rfl⟩
    rw [hneg, one_pow]
    have hne : ((m + m : ℕ) : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos (m + m)).ne'
    field_simp [hne]; ring
  · rw [if_neg hk]; obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hk
    have hneg : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by exact Even.neg_one_pow ⟨m + 1, by omega⟩
    rw [hneg, one_pow]; ring
private lemma sPw [MeasurableSpace SO3] [BorelSpace SO3] (mu : Measure SO3)
    [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    (v u : Vec3) (k : ℕ) (hk : 0 < k) :
    (∫ g : SO3, (inner ℝ (rotVec g v) u) ^ k ∂mu) =
      if Even k then (‖v‖ * ‖u‖) ^ k / ((k : ℝ) + 1) else 0 := by
  by_cases hv : v = 0
  · simp [hv, rot_zero, zero_pow hk.ne']
  · by_cases hu : u = 0
    · simp [hu, zero_pow hk.ne']
    · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv; have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      let v1 : Vec3 := ‖v‖⁻¹ • v; let u1 : Vec3 := ‖u‖⁻¹ • u
      have hv1 : ‖v1‖ = 1 := by simp [v1, norm_smul, ic0 hvn]
      have hu1 : ‖u1‖ = 1 := by simp [u1, norm_smul, ic0 hun]
      have hscale : ∀ g : SO3, (inner ℝ (rotVec g v) u) ^ k =
            (‖v‖ * ‖u‖) ^ k * (inner ℝ (rotVec g v1) u1) ^ k := fun g => by
        have : inner ℝ (rotVec g v) u = (‖v‖ * ‖u‖) * inner ℝ (rotVec g v1) u1 := by
          simp only [v1, u1, rot_smul, isl, isr]
          field_simp [hvn, hun]
        rw [this, mul_pow]
      simp_rw [hscale]
      rw [icm, sAr mu v1 u1 hv1 hu1 (fun t : ℝ => t ^ k) (continuous_pow k),
        smul_eq_mul, icc_pow k]
      split_ifs <;> ring
private lemma so3_int [MeasurableSpace SO3] [BorelSpace SO3] (mu : Measure SO3)
    [mu.IsHaarMeasure] [IsProbabilityMeasure mu] (v : Vec3) :
    (∫ g : SO3, rotVec g v ∂mu) = 0 := by
  refine ext_inner_right ℝ fun u => ?_
  have hcont : Continuous (fun g : SO3 => rotVec g v) :=
    (cRL _)
  have hin : inner ℝ (∫ g : SO3, rotVec g v ∂mu) u = ∫ g : SO3, inner ℝ (rotVec g v) u ∂mu := by
    simpa [icV] using (ContinuousLinearMap.integral_comp_comm (innerSL ℝ u) (iSO3V hcont)).symm
  rw [hin, inner_zero_left]; simpa using sPw mu v u 1 Nat.one_pos
private lemma so3_mom [MeasurableSpace SO3] [BorelSpace SO3] (mu : Measure SO3)
    [mu.IsHaarMeasure] [IsProbabilityMeasure mu] (v a b : Vec3) :
    (∫ g : SO3, inner ℝ (rotVec g v) a * inner ℝ (rotVec g v) b ∂mu) =
      (1 / 3 : ℝ) * ‖v‖ ^ 2 * inner ℝ a b := by
  have hpol : ∀ g : SO3, inner ℝ (rotVec g v) a * inner ℝ (rotVec g v) b =
        (1 / 4 : ℝ) * ((inner ℝ (rotVec g v) (a + b)) ^ 2 -
          (inner ℝ (rotVec g v) (a - b)) ^ 2) := fun g => by
    rw [iar, isR]; ring
  have hc (u : Vec3) : Integrable (fun g : SO3 => (inner ℝ (rotVec g v) u) ^ 2) mu :=
    iSO3 (((cRL v).inner continuous_const).pow 2)
  simp_rw [hpol]
  rw [icm, isubR (hc (a + b)) (hc (a - b)), sPw mu v (a + b) 2 (bL rfl),
    sPw mu v (a - b) 2 (bL rfl)]
  simp only [show Even 2 from ⟨1, rfl⟩, ↓reduceIte, Nat.cast_ofNat, mul_pow]
  have h1 : ‖a + b‖ ^ 2 - ‖a - b‖ ^ 2 = 4 * inner ℝ a b := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  linarith [show (1 / 4 : ℝ) * (‖v‖ ^ 2 * ‖a + b‖ ^ 2 / 3 - ‖v‖ ^ 2 * ‖a - b‖ ^ 2 / 3) =
    (1 / 12 : ℝ) * ‖v‖ ^ 2 * (‖a + b‖ ^ 2 - ‖a - b‖ ^ 2) by ring,
    congr_arg (fun t => (1 / 12 : ℝ) * ‖v‖ ^ 2 * t) h1]
private lemma so3_mm3 [MeasurableSpace SO3] [BorelSpace SO3] (mu : Measure SO3)
    [mu.IsHaarMeasure] [IsProbabilityMeasure mu] (v a b c : Vec3) :
    (∫ g : SO3, inner ℝ (rotVec g v) a * inner ℝ (rotVec g v) b *
        inner ℝ (rotVec g v) c ∂mu) = 0 := by
  have hpol : ∀ g : SO3, inner ℝ (rotVec g v) a * inner ℝ (rotVec g v) b * inner ℝ (rotVec g v) c =
        (1 / 24 : ℝ) * ( (inner ℝ (rotVec g v) (a + b + c)) ^ 3 -
          (inner ℝ (rotVec g v) (a + b - c)) ^ 3 -
          (inner ℝ (rotVec g v) (a - b + c)) ^ 3 +
          (inner ℝ (rotVec g v) (a - b - c)) ^ 3) := fun g => by
    simp only [iar, isR]; ring
  have hc (u : Vec3) : Integrable (fun g : SO3 => (inner ℝ (rotVec g v) u) ^ 3) mu :=
    iSO3 (((cRL v).inner continuous_const).pow 3)
  have h3 (u : Vec3) : (∫ g : SO3, (inner ℝ (rotVec g v) u) ^ 3 ∂mu) = 0 := by
    rw [sPw mu v u 3 (bL rfl)]
    have hne3 : ¬ Even 3 := fun ⟨m, hm⟩ => by omega
    simp [hne3]
  simp_rw [hpol]; let p3 (u : Vec3) (g : SO3) : ℝ := (inner ℝ (rotVec g v) u) ^ 3
  have i1 := subI (hc (a + b + c)) (hc (a + b - c)); have i2 := subI i1 (hc (a - b + c))
  have hlin : (∫ g : SO3, (p3 (a + b + c) g - p3 (a + b - c) g -
      p3 (a - b + c) g + p3 (a - b - c) g) ∂mu) = 0 := by
    rw [iaddR i2 (hc (a - b - c)), isubR i1 (hc (a - b + c)),
      isubR (hc (a + b + c)) (hc (a + b - c))]
    simp only [h3]; ring
  rw [icm]; exact (congr_arg ((1 / 24 : ℝ) * ·) hlin).trans (by ring)
private lemma sM4 [MeasurableSpace SO3] [BorelSpace SO3] (mu : Measure SO3)
    [mu.IsHaarMeasure] [IsProbabilityMeasure mu] (v a b c d : Vec3) :
    (∫ g : SO3, inner ℝ (rotVec g v) a * inner ℝ (rotVec g v) b *
        inner ℝ (rotVec g v) c * inner ℝ (rotVec g v) d ∂mu) =
      (‖v‖ ^ 4 / 15) * ( inner ℝ a b * inner ℝ c d + inner ℝ a c * inner ℝ b d +
        inner ℝ a d * inner ℝ b c) := by
  let p4 (u : Vec3) (g : SO3) : ℝ := (inner ℝ (rotVec g v) u) ^ 4
  have hpol : ∀ g : SO3, inner ℝ (rotVec g v) a * inner ℝ (rotVec g v) b *
        inner ℝ (rotVec g v) c * inner ℝ (rotVec g v) d =
        (1 / 192 : ℝ) * ( p4 (a + b + c + d) g - p4 (a + b + c - d) g -
          p4 (a + b - c + d) g + p4 (a + b - c - d) g -
          p4 (a - b + c + d) g + p4 (a - b + c - d) g +
          p4 (a - b - c + d) g - p4 (a - b - c - d) g) := fun g => by
    simp only [p4, iar, isR]; ring
  have hc (u : Vec3) : Integrable (p4 u) mu := iSO3 (((cRL v).inner continuous_const).pow 4)
  have h4 (u : Vec3) : (∫ g : SO3, p4 u g ∂mu) = ‖v‖ ^ 4 / 5 * (‖u‖ ^ 2) ^ 2 := by
    change (∫ g : SO3, (inner ℝ (rotVec g v) u) ^ 4 ∂mu) = _
    rw [sPw mu v u 4 (bL rfl)]
    simp only [show Even 4 from ⟨2, rfl⟩, ↓reduceIte, Nat.cast_ofNat, mul_pow]; ring
  let s (u : Vec3) : ℝ := (‖u‖ ^ 2) ^ 2
  have hnPl : (1 / 192 : ℝ) * ( s (a + b + c + d) - s (a + b + c - d) -
        s (a + b - c + d) + s (a + b - c - d) -
        s (a - b + c + d) + s (a - b + c - d) +
        s (a - b - c + d) - s (a - b - c - d)) =
      (1 / 3 : ℝ) * ( inner ℝ a b * inner ℝ c d + inner ℝ a c * inner ℝ b d +
        inner ℝ a d * inner ℝ b c) := by
    have h1 (x : Vec3) : s (x + d) - s (x - d) = 8 * (‖x‖ ^ 2 + ‖d‖ ^ 2) * inner ℝ x d := by
      dsimp only [s]; rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have h2 (y : Vec3) : (s (y + c + d) - s (y + c - d)) - (s (y - c + d) - s (y - c - d)) =
        32 * inner ℝ y c * inner ℝ y d + 16 * (‖y‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) * inner ℝ c d := by
      rw [h1, h1, norm_add_sq_real, norm_sub_sq_real, ial, isL]; ring
    have h3 := congr_arg₂ (· - ·) (h2 (a + b)) (h2 (a - b))
    rw [norm_add_sq_real, norm_sub_sq_real, ial, ial, isL, isL] at h3
    linarith only [h3]
  simp_rw [hpol]
  have i4 (u1 u2 u3 u4 : Vec3) :
      Integrable (fun g => (p4 u1 g - p4 u2 g) - (p4 u3 g - p4 u4 g)) mu :=
    subI (subI (hc u1) (hc u2)) (subI (hc u3) (hc u4))
  have hsub4 (u1 u2 u3 u4 : Vec3) : (∫ g : SO3, ((p4 u1 g - p4 u2 g) - (p4 u3 g - p4 u4 g)) ∂mu) =
      ‖v‖ ^ 4 / 5 * ((s u1 - s u2) - (s u3 - s u4)) := by
    rw [isubR (subI (hc u1) (hc u2)) (subI (hc u3) (hc u4)),
      isubR (hc u1) (hc u2), isubR (hc u3) (hc u4), h4, h4, h4, h4]; dsimp only [s]; ring
  have hgroup : ∀ g : SO3, p4 (a + b + c + d) g - p4 (a + b + c - d) g - p4 (a + b - c + d) g +
          p4 (a + b - c - d) g - p4 (a - b + c + d) g + p4 (a - b + c - d) g +
          p4 (a - b - c + d) g - p4 (a - b - c - d) g =
        ((p4 (a + b + c + d) g - p4 (a + b + c - d) g) -
          (p4 (a + b - c + d) g - p4 (a + b - c - d) g)) -
        ((p4 (a - b + c + d) g - p4 (a - b + c - d) g) -
          (p4 (a - b - c + d) g - p4 (a - b - c - d) g)) := fun _ => by ring
  rw [icm]; simp_rw [hgroup]
  rw [isubR (i4 _ _ _ _) (i4 _ _ _ _), hsub4, hsub4]
  have := congr_arg (fun t => (‖v‖ ^ 4 / 5) * t) hnPl; linarith
private lemma sh_1d (D r : ℝ) (hD : 0 < D) (hr : 0 ≤ r) (hne : r ≠ D) : (1 / 2 : ℝ) *
      (∫ t in Icc (-1 : ℝ) 1, (D + r * t) /
          ((D ^ 2 + 2 * D * r * t + r ^ 2) * sqrt (D ^ 2 + 2 * D * r * t + r ^ 2))) =
      if r < D then 1 / D ^ 2 else 0 := by
  have hda : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < D ^ 2 + 2 * D * r * t + r ^ 2 := by
    intro t ht
    by_cases hlt : r < D
    · have : (D - r) ^ 2 ≤ D ^ 2 + 2 * D * r * t + r ^ 2 := by
        linarith [mll ht.1 (mnn hD.le hr)]
      have h2 : 0 < (D - r) ^ 2 := sq_pos_of_ne_zero (by linarith)
      linarith
    · have hgt : D < r := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      have : (r - D) ^ 2 ≤ D ^ 2 + 2 * D * r * t + r ^ 2 := by linarith [mll ht.1 (mnn hD.le hr)]
      have h2 : 0 < (r - D) ^ 2 := sq_pos_of_ne_zero (by linarith)
      linarith
  by_cases hr0 : r = 0
  · subst hr0; have hlt : (0 : ℝ) < D := hD; rw [if_pos hlt]
    have hsimp : ∀ t ∈ Icc (-1 : ℝ) 1, (D + 0 * t) / ((D ^ 2 + 2 * D * 0 * t + 0 ^ 2) *
          sqrt (D ^ 2 + 2 * D * 0 * t + 0 ^ 2)) = 1 / D ^ 2 := by
      intro t _
      simp only [zero_mul, mul_zero, add_zero, zero_pow two_ne_zero, sqrt_sq (hD.le)]
      field_simp [hD.ne']
    rw [setIntegral_congr_fun measurableSet_Icc hsimp,
      setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
    norm_num; ring
  · have haL : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    let q : ℝ → ℝ := fun t => D ^ 2 + 2 * D * r * t + r ^ 2
    let F : ℝ → ℝ := fun t => (r + D * t) / (D ^ 2 * sqrt (q t))
    have hFdv : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt F ((D + r * t) / (q t * sqrt (q t))) t := by
      intro t ht
      have ht' : t ∈ Icc (-1 : ℝ) 1 := by rwa [uIcc_of_le (by linarith : (-1 : ℝ) ≤ 1)] at ht
      have hqt : 0 < q t := hda t ht'; have hsqt : 0 < sqrt (q t) := sqrt_pos.mpr hqt
      have hdq : HasDerivAt q (2 * D * r) t := by
        have h1 : HasDerivAt (fun x : ℝ => D ^ 2 + 2 * D * r * x) (2 * D * r) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * D * r)).const_add (D ^ 2)
        simpa [q] using h1.add_const (r ^ 2)
      have hds : HasDerivAt (fun x => D ^ 2 * sqrt (q x))
          (D ^ 2 * (2 * D * r / (2 * sqrt (q t)))) t :=
        (hdq.sqrt (hqt.ne')).const_mul (D ^ 2)
      have hdn : HasDerivAt (fun x => r + D * x) D t := by
        simpa using ((hasDerivAt_id t).const_mul D).const_add r
      have hdNe : D ^ 2 * sqrt (q t) ≠ 0 := by positivity
      have hraw := hdn.div hds hdNe; have hsq : sqrt (q t) ^ 2 = q t := sq_sqrt (hqt.le)
      have hDne : D ≠ 0 := hD.ne'; have hqne : q t ≠ 0 := hqt.ne'
      have hsne : sqrt (q t) ≠ 0 := hsqt.ne'
      have halg : (D * (D ^ 2 * sqrt (q t)) -
            (r + D * t) * (D ^ 2 * (2 * D * r / (2 * sqrt (q t))))) /
            (D ^ 2 * sqrt (q t)) ^ 2 =
          (D + r * t) / (q t * sqrt (q t)) := by
        rw [div_eq_div_iff (pnz 2 hdNe) (mul_ne_zero hqne hsne), mul_pow, hsq, sub_mul,
          show (r + D * t) * (D ^ 2 * (2 * D * r / (2 * sqrt (q t)))) * (q t * sqrt (q t)) =
            (r + D * t) * D ^ 2 * (D * r) * q t * ((2 * sqrt (q t)) * (2 * sqrt (q t))⁻¹) by
            rw [div_eq_mul_inv]; ring, mc0 (mul_ne_zero two_ne_zero hsne),
          show D * (D ^ 2 * sqrt (q t)) * (q t * sqrt (q t)) = D ^ 3 * q t * sqrt (q t) ^ 2 by ring,
          hsq]; dsimp only [q]; ring
      rwa [halg] at hraw
    have hcont : ContinuousOn (fun t : ℝ => (D + r * t) / (q t * sqrt (q t))) (Icc (-1 : ℝ) 1) := by
      refine (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div ?_ ?_
      · have hcq : ContinuousOn q (Icc (-1 : ℝ) 1) :=
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
          continuousOn_const
        exact hcq.mul hcq.sqrt
      · intro t ht; exact ne_of_gt (mul_pos (hda t ht) (sqrt_pos.mpr (hda t ht)))
    rw [integral_Icc_eq_integral_Ioc,
      ← integral_of_le (by linarith : (-1 : ℝ) ≤ 1),
      integral_eq_sub_of_hasDerivAt hFdv
        (hcont.intervalIntegrable_of_Icc (by norm_num))]
    have hq1 : sqrt (q 1) = D + r := by
      rw [show q 1 = (D + r) ^ 2 by simp [q]; ring, sqrt_sq (by linarith)]
    have hqm1 : q (-1) = (D - r) ^ 2 := by simp [q]; ring
    have hDne : D ≠ 0 := hD.ne'; have hcP : D + r ≠ 0 := by linarith
    by_cases hlt : r < D
    · rw [if_pos hlt]
      have hsm1 : sqrt (q (-1)) = D - r := by rw [hqm1, sqrt_sq (by linarith)]
      have haO : D - r ≠ 0 := by linarith
      dsimp only [F]; rw [hq1, hsm1,
        div_sub_div _ _ (mul_ne_zero (pnz 2 hDne) hcP) (mul_ne_zero (pnz 2 hDne) haO),
        mul_div_assoc', div_eq_div_iff (mul_ne_zero (mul_ne_zero (pnz 2 hDne) hcP)
          (mul_ne_zero (pnz 2 hDne) haO)) (pnz 2 hDne)]; ring
    · rw [if_neg hlt]; have hgt : D < r := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      have hsm1 : sqrt (q (-1)) = r - D := by
        rw [hqm1, show (D - r) ^ 2 = (r - D) ^ 2 by ring, sqrt_sq (by linarith)]
      have haO : r - D ≠ 0 := by linarith
      dsimp only [F]; rw [hq1, hsm1,
        div_sub_div _ _ (mul_ne_zero (pnz 2 hDne) hcP) (mul_ne_zero (pnz 2 hDne) haO),
        mul_div_assoc', div_eq_iff (mul_ne_zero (mul_ne_zero (pnz 2 hDne) hcP)
          (mul_ne_zero (pnz 2 hDne) haO))]; ring
private lemma so3_orb [MeasurableSpace SO3] [BorelSpace SO3] (mu : Measure SO3)
    [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    (gConst mExt : ℝ) (r0 c y : Vec3) (hcr : c ≠ r0) (hne : ‖y‖ ≠ ‖c - r0‖) :
    (∫ g : SO3, newtonField gConst mExt r0 (c + rotVec g y) ∂mu) =
      if ‖y‖ < ‖c - r0‖ then newtonField gConst mExt r0 c else 0 := by
  let D : ℝ := ‖c - r0‖; have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hcr)
  let e : Vec3 := outwardUnit c r0
  have he : ‖e‖ = 1 := by
    rw [show e = ‖c - r0‖⁻¹ • (c - r0) from rfl, norm_smul, norm_inv, norm_norm, ic0 (hD.ne')]
  have hce : c - r0 = D • e := by simp [e, outwardUnit, smul_smul, mc0 (hD.ne'), D]
  have hnonzero : ∀ g : SO3, c + rotVec g y - r0 ≠ 0 := fun g h0 => by
    have : rotVec g y = -(c - r0) := by
      have : (c - r0) + rotVec g y = 0 := by
        calc (c - r0) + rotVec g y = c + rotVec g y - r0 := by abel
          _ = 0 := h0
      exact eq_neg_of_add_eq_zero_right this
    have hnm := congr_arg norm this; rw [rNm, norm_neg] at hnm; exact hne hnm
  have hcont : Continuous (fun g : SO3 => newtonField gConst mExt r0 (c + rotVec g y)) := by
    unfold newtonField
    have hsub : Continuous (fun g : SO3 => c + rotVec g y - r0) :=
      (continuous_const.add ((cRL _))).sub continuous_const
    exact ((continuous_const.div (hsub.norm.pow 3)
      fun g => pnz 3 (norm_ne_zero_iff.mpr (hnonzero g))).neg).smul hsub
  let I : Vec3 := ∫ g : SO3, newtonField gConst mExt r0 (c + rotVec g y) ∂mu
  have hgC : I = (inner ℝ I e) • e := by
    obtain ⟨h, hhe, hhall⟩ := so3_half e he
    have hrotI : rotVec h I = I := by
      have hlin : rotVec h I =
          ∫ g : SO3, rotVec h (newtonField gConst mExt r0 (c + rotVec g y)) ∂mu :=
        ((rotLIE h).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
          (hcont.integrable_of_hasCompactSupport
        (.of_compactSpace _))).symm
      rw [hlin]
      have hfn : ∀ g : SO3, rotVec h (newtonField gConst mExt r0 (c + rotVec g y)) =
            newtonField gConst mExt r0 (c + rotVec (h * g) y) := fun g => by
        unfold newtonField
        have hv : c + rotVec (h * g) y - r0 = rotVec h (c + rotVec g y - r0) := by
          rw [show c + rotVec g y - r0 = (c - r0) + rotVec g y by abel,
            show c + rotVec (h * g) y - r0 = (c - r0) + rotVec (h * g) y by abel,
            rot_add, hce, rot_smul, hhe, rot_mul]
        rw [hv, rNm, rot_smul]
      simp_rw [hfn]
      have hmp : MeasurePreserving (fun g : SO3 => h * g) mu mu :=
        ⟨(continuous_const_mul h).measurable, map_mul_left_eq_self mu h⟩
      exact hmp.integral_comp (Homeomorph.mulLeft h).measurableEmbedding
        (fun g : SO3 => newtonField gConst mExt r0 (c + rotVec g y))
    have hfix := hhall I; rw [hrotI] at hfix
    have : (2 : ℝ) • I = (2 * inner ℝ I e) • e := by
      rw [two_smul]
      calc I + I = (2 * inner ℝ I e) • e - I + I := by nth_rw 1 [hfix]
        _ = (2 * inner ℝ I e) • e := sub_add_cancel _ _
    have h2 := congr_arg (fun w : Vec3 => (1 / 2 : ℝ) • w) this; simpa [smul_smul] using h2
  change I = _; rw [hgC]
  have hinnerI : inner ℝ I e =
      ∫ g : SO3, inner ℝ (newtonField gConst mExt r0 (c + rotVec g y)) e ∂mu := by
    have := (innerSL ℝ e).integral_comp_comm (hcont.integrable_of_hasCompactSupport (μ := mu)
        (HasCompactSupport.of_compactSpace _))
    simpa [I, icV] using this.symm
  rw [hinnerI]; let r : ℝ := ‖y‖; have hr : 0 ≤ r := norm_nonneg y
  by_cases hy0 : y = 0
  · subst hy0
    have hlt : ‖(0 : Vec3)‖ < D := by simpa using hD
    rw [if_pos hlt]
    simp only [rot_zero, add_zero, integral_const, probReal_univ, one_smul, newtonField, hce, isl,
      isn, he, one_pow, mul_one, smul_smul]
  · let y1 : Vec3 := r⁻¹ • y
    have hy1 : ‖y1‖ = 1 := by simp [y1, r, norm_smul, ic0 (norm_ne_zero_iff.mpr hy0)]
    let psi : ℝ → ℝ := fun t => -(gConst * mExt) * ((D + r * t) /
          ((D ^ 2 + 2 * D * r * t + r ^ 2) * sqrt (D ^ 2 + 2 * D * r * t + r ^ 2)))
    have het : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < D ^ 2 + 2 * D * r * t + r ^ 2 := by
      intro t ht
      have h1 : (D - r) ^ 2 ≤ D ^ 2 + 2 * D * r * t + r ^ 2 := by linarith [mll ht.1 (mnn hD.le hr)]
      exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)) h1
    let clamp : ℝ → ℝ := fun t => max (-1) (min 1 t)
    have haJ : ∀ t : ℝ, clamp t ∈ Icc (-1 : ℝ) 1 := fun t =>
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hai : ∀ t ∈ Icc (-1 : ℝ) 1, clamp t = t := fun t ht => by
      simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
    let psic : ℝ → ℝ := fun t => psi (clamp t); have hbH : Continuous psic := by
      have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
      have hq : Continuous (fun t : ℝ => D ^ 2 + 2 * D * r * clamp t + r ^ 2) :=
        (continuous_const.add (continuous_const.mul hc)).add continuous_const
      exact continuous_const.mul
        ((continuous_const.add (continuous_const.mul hc)).div (hq.mul hq.sqrt)
          fun t => ne_of_gt (mul_pos (het _ (haJ t))
            (sqrt_pos.mpr (het _ (haJ t)))))
    have hrewrite : ∀ g : SO3, inner ℝ (newtonField gConst mExt r0 (c + rotVec g y)) e =
          psic (inner ℝ (rotVec g y1) e) := fun g => by
      let t : ℝ := inner ℝ (rotVec g y1) e; have ht : t ∈ Icc (-1 : ℝ) 1 := by
        have := ain (rotVec g y1) e
        rw [rNm, hy1, he, mul_one] at this; exact abs_le.mp this
      have hhl : rotVec g y = r • rotVec g y1 := by
        simp [y1, rot_smul, smul_smul, mc0 (norm_ne_zero_iff.mpr hy0), r]
      have hgN : c + rotVec g y - r0 = D • e + r • rotVec g y1 := by rw [← hce, hhl]; abel
      have hnsq : ‖c + rotVec g y - r0‖ ^ 2 = D ^ 2 + 2 * D * r * t + r ^ 2 := by
        rw [hgN, norm_add_sq_real, norm_smul, norm_smul, he, rNm, hy1,
          norm_eq_abs, norm_eq_abs, abs_of_pos hD, abs_of_nonneg hr,
          isl, isr]
        simp only [t, icV e (rotVec g y1)]; ring
      have hn3 : ‖c + rotVec g y - r0‖ ^ 3 =
          (D ^ 2 + 2 * D * r * t + r ^ 2) * sqrt (D ^ 2 + 2 * D * r * t + r ^ 2) := by
        have h1 : sqrt (D ^ 2 + 2 * D * r * t + r ^ 2) = ‖c + rotVec g y - r0‖ := by
          rw [← hnsq, sqrt_sq (norm_nonneg _)]
        rw [h1, ← hnsq]; ring
      have hin : inner ℝ (c + rotVec g y - r0) e = D + r * t := by
        rw [hgN, ial, isl, isl, isn, he]
        simp only [t]; ring
      simp only [psic, hai t ht, psi, newtonField, isl, hin, hn3, t]; ring
    simp_rw [hrewrite]
    have hbL : Set.EqOn psic psi (Icc (-1 : ℝ) 1) := fun t ht => by
      change psi (clamp t) = psi t; rw [hai t ht]
    rw [sAr mu y1 e hy1 he psic hbH, smul_eq_mul, setIntegral_congr_fun measurableSet_Icc hbL]
    dsimp only [psi]; rw [icm]
    rw [show (1 / 2 : ℝ) * (-(gConst * mExt) * ∫ t in Icc (-1 : ℝ) 1,
          (D + r * t) / ((D ^ 2 + 2 * D * r * t + r ^ 2) * sqrt (D ^ 2 + 2 * D * r * t + r ^ 2))) =
      -(gConst * mExt) * ((1 / 2 : ℝ) * ∫ t in Icc (-1 : ℝ) 1,
          (D + r * t) / ((D ^ 2 + 2 * D * r * t + r ^ 2) *
            sqrt (D ^ 2 + 2 * D * r * t + r ^ 2))) by ring, sh_1d D r hD hr hne]
    by_cases hlt : r < D
    · rw [if_pos hlt, if_pos hlt]
      simp only [newtonField, hce, norm_smul, he, mul_one, norm_eq_abs, abs_of_pos hD, smul_smul]
      congr 1; field_simp [hD.ne']
    · rw [if_neg hlt, if_neg hlt]; simp
private lemma sRd (rho : Vec3 → ℝ) (gConst mExt : ℝ) (r0 a : Vec3)
    (R : ℝ) (hint : Integrable rho) (hsupp : ∀ x, R < ‖x - a‖ → rho x = 0)
    (hrad : ∀ g : SO3, ∀ x : Vec3, rho (a + rotVec g (x - a)) = rho x)
    (hdist : R < ‖a - r0‖) :
    (∫ x : Vec3, rho x • newtonField gConst mExt r0 x) =
      totalMass rho • newtonField gConst mExt r0 a := by
  by_cases hRneg : R < 0
  · have h0 : rho = 0 := by
      ext x; exact hsupp x (lt_of_lt_of_le hRneg (norm_nonneg _))
    simp [h0, totalMass]
  · have hR : 0 ≤ R := le_of_not_gt hRneg
    have har : a ≠ r0 := fun h => by
      have : R < 0 := by simpa [h] using hdist
      linarith
    have hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall a R, ‖newtonField gConst mExt r0 x‖ ≤ M := by
      have hcont : ContinuousOn (newtonField gConst mExt r0) (closedBall a R) := by
        unfold newtonField
        have hs : ContinuousOn (fun x : Vec3 => x - r0) (closedBall a R) :=
          continuousOn_id.sub continuousOn_const
        refine ((continuousOn_const.div (hs.norm.pow 3) ?_).neg).smul hs
        intro x hx
        have hxR : ‖x - a‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx
        have : ‖a - r0‖ ≤ ‖a - x‖ + ‖x - r0‖ := by simpa using norm_add_le (a - x) (x - r0)
        rw [norm_sub_rev a x] at this
        have hpos : 0 < ‖x - r0‖ := by linarith
        exact pnz 3 (hpos.ne')
      obtain ⟨M, hM⟩ := (kCB a R).exists_bound_of_continuousOn hcont
      exact ⟨max M 0, le_max_right M 0, fun x hx => le_trans (hM x hx) (le_max_left M 0)⟩
    obtain ⟨M, hM0, hM⟩ := hbound
    have hbr : ∀ g : SO3, (∫ x : Vec3, rho x • newtonField gConst mExt r0 (a + rotVec g (x - a))) =
          ∫ x : Vec3, rho x • newtonField gConst mExt r0 x := fun g => by
      have hmp : MeasurePreserving (fun x : Vec3 => a + rotVec g (x - a)) volume volume := by
        have hcomp : (fun x : Vec3 => a + rotVec g (x - a)) =
            (fun z => a + z) ∘ rotVec g ∘ (fun x => x - a) := rfl
        rw [hcomp]; exact (measurePreserving_add_left volume a).comp ((mp_rot g).comp
            (measurePreserving_sub_right volume a))
      let hhomeo : Homeomorph Vec3 Vec3 :=
        ((Homeomorph.subRight a).trans (rotLIE g).toHomeomorph).trans (Homeomorph.addLeft a)
      have hheq : (hhomeo : Vec3 → Vec3) = fun x : Vec3 => a + rotVec g (x - a) := by
        funext x; change a + (rotLIE g) (x - a) = a + rotVec g (x - a); rfl
      have hme : MeasurableEmbedding (fun x : Vec3 => a + rotVec g (x - a)) := by
        rw [← hheq]; exact hhomeo.measurableEmbedding
      have hfn : (fun x : Vec3 => rho x • newtonField gConst mExt r0 (a + rotVec g (x - a))) =
          (fun y : Vec3 => rho y • newtonField gConst mExt r0 y) ∘
            fun x : Vec3 => a + rotVec g (x - a) := by
        funext x; dsimp only [Function.comp]; rw [hrad g x]
      exact hfn ▸ hmp.integral_comp hme (fun y : Vec3 => rho y • newtonField gConst mExt r0 y)
    let _ : MeasurableSpace SO3 := borel SO3; have : BorelSpace SO3 := ⟨rfl⟩
    obtain ⟨so3Haar, hHaar, hProb⟩ := so3_ex
    have hah : Integrable
        (fun p : SO3 × Vec3 => rho p.2 • newtonField gConst mExt r0 (a + rotVec p.1 (p.2 - a)))
        (so3Haar.prod volume) := by
      have hdom : Integrable (fun p : SO3 × Vec3 => M * ‖rho p.2‖) (so3Haar.prod volume) :=
        (cmI hint.norm M).comp_snd so3Haar
      have hdE : Measurable
          (fun p : SO3 × Vec3 => newtonField gConst mExt r0 (a + rotVec p.1 (p.2 - a))) := by
        have hs : Measurable (fun p : SO3 × Vec3 => a + rotVec p.1 (p.2 - a) - r0) :=
          (measurable_const.add (cont_rot.measurable.comp
            (measurable_fst.prodMk (measurable_snd.sub measurable_const)))).sub measurable_const
        exact ((measurable_const.div (hs.norm.pow_const 3)).neg).smul hs
      refine hdom.mono'
        ((hint.comp_snd so3Haar).aestronglyMeasurable.smul hdE.aestronglyMeasurable) ?_
      filter_upwards with p
      rw [norm_smul]
      by_cases hp : ‖p.2 - a‖ ≤ R
      · have hmem : a + rotVec p.1 (p.2 - a) ∈ closedBall a R := by
          simpa [mem_closedBall, dist_eq_norm, rNm] using hp
        calc |rho p.2| * ‖newtonField gConst mExt r0 (a + rotVec p.1 (p.2 - a))‖
            = ‖newtonField gConst mExt r0 (a + rotVec p.1 (p.2 - a))‖ * |rho p.2| := mul_comm _ _
          _ ≤ M * |rho p.2| := mlr (hM _ hmem) (ann (rho p.2))
      · simp [hsupp p.2 (lt_of_not_ge hp)]
    calc (∫ x : Vec3, rho x • newtonField gConst mExt r0 x) = ∫ g : SO3, (∫ x : Vec3,
              rho x • newtonField gConst mExt r0 (a + rotVec g (x - a))) ∂so3Haar := by
            simp_rw [hbr]; simp
      _ = ∫ x : Vec3, (∫ g : SO3,
              rho x • newtonField gConst mExt r0 (a + rotVec g (x - a)) ∂so3Haar) :=
            integral_integral_swap hah
      _ = ∫ x : Vec3, rho x • newtonField gConst mExt r0 a := by
            congr 1; ext x
            by_cases hx : ‖x - a‖ ≤ R
            · have hlt : ‖x - a‖ < ‖a - r0‖ := lt_of_le_of_lt hx hdist
              rw [isV, so3_orb so3Haar gConst mExt r0 a (x - a) har (ne_of_lt hlt), if_pos hlt]
            · simp [hsupp x (lt_of_not_ge hx)]
      _ = totalMass rho • newtonField gConst mExt r0 a := iscV rho (newtonField gConst mExt r0 a)
private lemma sh_ball (gConst mExt : ℝ) (r0 a : Vec3) (R : ℝ) (hR : 0 ≤ R) (hdist : R < ‖a - r0‖) :
    (∫ x in closedBall a R, newtonField gConst mExt r0 x) =
      (4 / 3 * pi * R ^ 3) • newtonField gConst mExt r0 a := by
  let rho : Vec3 → ℝ := indicator (closedBall a R) (fun _ => (1 : ℝ)); have hint : Integrable rho :=
    (continuousOn_const.integrableOn_compact (kCB a R)).integrable_indicator mCB
  have hsupp : ∀ x, R < ‖x - a‖ → rho x = 0 := fun x hx => indicator_of_notMem
    (fun h => not_lt_of_ge (by rwa [mem_closedBall, dist_eq_norm] at h) hx) _
  have hrad : ∀ g : SO3, ∀ x : Vec3, rho (a + rotVec g (x - a)) = rho x := fun g x => by
    have hm : a + rotVec g (x - a) ∈ closedBall a R ↔ x ∈ closedBall a R := by
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, rNm]
    by_cases hx : x ∈ closedBall a R
    · simp only [rho, indicator_of_mem hx, indicator_of_mem (hm.mpr hx)]
    · simp only [rho, indicator_of_notMem hx, indicator_of_notMem (mt hm.mp hx)]
  have hsh := sRd rho gConst mExt r0 a R hint hsupp hrad hdist
  have hfn : (fun x : Vec3 => rho x • newtonField gConst mExt r0 x) =
      indicator (closedBall a R) (newtonField gConst mExt r0) := funext fun x => by
    by_cases hx : x ∈ closedBall a R <;>
      simp only [rho, indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true,
        one_smul, zero_smul]
  have htm : totalMass rho = 4 / 3 * pi * R ^ 3 := by
    rw [totalMass, iiR mCB, scR, mul_one, measureReal_def,
      EuclideanSpace.volume_closedBall_fin_three, toReal_mul, toReal_pow,
      toReal_ofReal hR, toReal_ofReal (by positivity)]; ring
  rw [hfn, iiV mCB, htm] at hsh; exact hsh
private lemma nSh (gConst mExt : ℝ) (r0 a : Vec3) (R1 R2 : ℝ)
    (hR1 : 0 ≤ R1) (hR12 : R1 ≤ R2) (hdist : R2 < ‖a - r0‖) :
    (∫ x in closedBall a R2 \ closedBall a R1, newtonField gConst mExt r0 x) =
      (4 / 3 * pi * (R2 ^ 3 - R1 ^ 3)) • newtonField gConst mExt r0 a := by
  have hsub : closedBall a R1 ⊆ closedBall a R2 := closedBall_subset_closedBall hR12
  have hcont : ContinuousOn (newtonField gConst mExt r0) (closedBall a R2) := by
    unfold newtonField
    have hs : ContinuousOn (fun x : Vec3 => x - r0) (closedBall a R2) :=
      continuousOn_id.sub continuousOn_const
    refine ((continuousOn_const.div (hs.norm.pow 3) ?_).neg).smul hs
    intro x hx
    have hxR : ‖x - a‖ ≤ R2 := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hpos : 0 < ‖x - r0‖ := by
      have : ‖a - r0‖ ≤ ‖a - x‖ + ‖x - r0‖ := by simpa using norm_add_le (a - x) (x - r0)
      rw [norm_sub_rev a x] at this; linarith
    exact pnz 3 (hpos.ne')
  have hint : IntegrableOn (newtonField gConst mExt r0) (closedBall a R2) :=
    hcont.integrableOn_compact (kCB a R2)
  have hunion : (closedBall a R2 \ closedBall a R1) ∪ closedBall a R1 =
      closedBall a R2 := sdiff_union_of_subset hsub
  have hsplit := setIntegral_union (s := closedBall a R2 \ closedBall a R1) (t := closedBall a R1)
    disjoint_sdiff_left mCB
    (hint.mono_set sdiff_subset) (hint.mono_set hsub)
  rw [hunion, sh_ball gConst mExt r0 a R2 (le_trans hR1 hR12) hdist,
    sh_ball gConst mExt r0 a R1 hR1 (lt_of_le_of_lt hR12 hdist)] at hsplit
  have hres : (∫ x in closedBall a R2 \ closedBall a R1, newtonField gConst mExt r0 x) =
      (4 / 3 * pi * R2 ^ 3) • newtonField gConst mExt r0 a -
        (4 / 3 * pi * R1 ^ 3) • newtonField gConst mExt r0 a :=
    eq_sub_of_add_eq hsplit.symm
  rw [hres, ← sub_smul]; congr 1; ring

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
        (4 / 3 * pi * (R2 ^ 3 - R1 ^ 3)) • newtonField gConst mExt r0 a) :=
  ⟨⟨Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts SO3),
      Measure.isHaarMeasure_haarMeasure _, ⟨Measure.haarMeasure_self⟩⟩,
    fun mu nu _ _ _ _ => so3_uniq mu nu, fun mu _ _ => ⟨so3_mulR mu,
        so3_invM mu,
        fun v e phi hv he hphi => sAr mu v e hv he phi hphi,
        so3_int mu, so3_mom mu, so3_mm3 mu, sM4 mu,
        so3_orb mu⟩, nSh⟩

/-! ### 3: Well-posedness, force-average invariance, and radial collinearity -/
private lemma new_nor {gConst mExt : ℝ} (hg : 0 < gConst) (hm : 0 < mExt)
    {r0 x : Vec3} (hx : x ≠ r0) :
    ‖newtonField gConst mExt r0 x‖ = gConst * mExt / ‖x - r0‖ ^ 2 := by
  have hd : 0 < ‖x - r0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  unfold newtonField; rw [norm_smul, norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  field_simp [hd.ne']
private lemma new_ne {gConst mExt : ℝ} (hg : 0 < gConst) (hm : 0 < mExt)
    {r0 x : Vec3} (hx : x ≠ r0) :
    newtonField gConst mExt r0 x ≠ 0 := by
  rw [← norm_ne_zero_iff, new_nor hg hm hx]
  have hd : 0 < ‖x - r0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx); positivity
private lemma newtonFieldInv_ne {gConst mExt : ℝ} (hg : 0 < gConst) (hm : 0 < mExt)
    {r0 w : Vec3} (hw : w ≠ 0) :
    newtonFieldInv gConst mExt r0 w ≠ r0 := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hmu : 0 < sqrt (gConst * mExt) := sqrt_pos.mpr (mul_pos hg hm)
  unfold newtonFieldInv
  intro h
  have h0 : (sqrt (gConst * mExt) / (‖w‖ * sqrt ‖w‖)) • w = 0 := by
    have h1 : -((sqrt (gConst * mExt) / (‖w‖ * sqrt ‖w‖)) • w) = 0 := by
      calc -((sqrt (gConst * mExt) / (‖w‖ * sqrt ‖w‖)) • w) =
          r0 - (sqrt (gConst * mExt) / (‖w‖ * sqrt ‖w‖)) • w - r0 := by abel
        _ = 0 := by rw [h, sub_self]
    exact neg_eq_zero.mp h1
  rcases smul_eq_zero.mp h0 with hc | hwe
  · linarith [show 0 < sqrt (gConst * mExt) / (‖w‖ * sqrt ‖w‖) by positivity]
  · exact hw hwe
private lemma new_rig {gConst mExt : ℝ} (hg : 0 < gConst) (hm : 0 < mExt)
    (r0 : Vec3) {w : Vec3} (hw : w ≠ 0) :
    newtonField gConst mExt r0 (newtonFieldInv gConst mExt r0 w) = w := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw; have hsw : 0 < sqrt ‖w‖ := sqrt_pos.mpr hwn
  have hmu : 0 < gConst * mExt := mul_pos hg hm
  have hsmu : 0 < sqrt (gConst * mExt) := sqrt_pos.mpr hmu
  unfold newtonField newtonFieldInv
  have hsub : r0 - (sqrt (gConst * mExt) / (‖w‖ * sqrt ‖w‖)) • w - r0 =
      -((sqrt (gConst * mExt) / (‖w‖ * sqrt ‖w‖)) • w) := by abel
  rw [hsub, norm_neg, norm_smul, norm_eq_abs, abs_of_pos (by positivity),
    smul_neg, smul_smul, neg_mul, neg_smul, neg_neg]
  have hc : gConst * mExt / (sqrt (gConst * mExt) / (‖w‖ * sqrt ‖w‖) * ‖w‖) ^ 3 *
      (sqrt (gConst * mExt) / (‖w‖ * sqrt ‖w‖)) = 1 := by
    have hs1 : sqrt ‖w‖ ^ 2 = ‖w‖ := sq_sqrt (hwn.le)
    have hs2 : sqrt (gConst * mExt) ^ 2 = gConst * mExt := sq_sqrt (hmu.le)
    rw [show sqrt (gConst * mExt) / (‖w‖ * sqrt ‖w‖) * ‖w‖ = sqrt (gConst * mExt) / sqrt ‖w‖ by
        rw [div_mul_eq_mul_div, mul_comm (sqrt (gConst * mExt)), mul_div_mul_left _ _ hwn.ne'],
      div_pow, div_div_eq_mul_div, div_mul_div_comm, div_eq_one_iff_eq (by positivity),
      show sqrt ‖w‖ ^ 3 = sqrt ‖w‖ ^ 2 * sqrt ‖w‖ by ring,
      show sqrt (gConst * mExt) ^ 3 = sqrt (gConst * mExt) ^ 2 * sqrt (gConst * mExt) by ring,
      hs1, hs2]; ring
  rw [hc, one_smul]
private lemma nF_linv {gConst mExt : ℝ} (hg : 0 < gConst) (hm : 0 < mExt)
    (r0 : Vec3) {x : Vec3} (hx : x ≠ r0) :
    newtonFieldInv gConst mExt r0 (newtonField gConst mExt r0 x) = x := by
  have hd : 0 < ‖x - r0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hmu : 0 < gConst * mExt := mul_pos hg hm
  have hsmu : 0 < sqrt (gConst * mExt) := sqrt_pos.mpr hmu
  rw [newtonFieldInv, new_nor hg hm hx]
  have hsqrt : sqrt (gConst * mExt / ‖x - r0‖ ^ 2) = sqrt (gConst * mExt) / ‖x - r0‖ := by
    rw [sqrt_div (hmu.le), sqrt_sq (hd.le)]
  rw [hsqrt]
  unfold newtonField; rw [smul_smul]
  have hc : sqrt (gConst * mExt) /
      (gConst * mExt / ‖x - r0‖ ^ 2 * (sqrt (gConst * mExt) / ‖x - r0‖)) *
      -(gConst * mExt / ‖x - r0‖ ^ 3) = -1 := by
    rw [mul_neg]; congr 1
    rw [show gConst * mExt / ‖x - r0‖ ^ 2 * (sqrt (gConst * mExt) / ‖x - r0‖) =
        gConst * mExt * sqrt (gConst * mExt) / (‖x - r0‖ ^ 2 * ‖x - r0‖) from
        div_mul_div_comm _ _ _ _, div_div_eq_mul_div, div_mul_div_comm,
      div_eq_one_iff_eq (by positivity)]; ring
  rw [hc, neg_one_smul, sub_neg_eq_add]; abel
private lemma rForce_int (rho : Vec3 → ℝ) (gConst mExt : ℝ) (r0 c : Vec3) (g : SO3) :
    rotatedForce rho gConst mExt r0 c g =
      ∫ y : Vec3, rho y • newtonField gConst mExt r0 (c + rotVec g (y - c)) := by
  let T : Vec3 → Vec3 := fun y => c + rotVec g (y - c)
  have hmp : MeasurePreserving T volume volume := by
    have : T = (fun z => c + z) ∘ rotVec g ∘ (fun y => y - c) := rfl
    rw [this]; exact (measurePreserving_add_left volume c).comp ((mp_rot g).comp
        (measurePreserving_sub_right volume c))
  let hhomeo : Homeomorph Vec3 Vec3 :=
    ((Homeomorph.subRight c).trans (rotLIE g).toHomeomorph).trans (Homeomorph.addLeft c)
  have hme : MeasurableEmbedding T := by
    have hheq : (hhomeo : Vec3 → Vec3) = T := by
      funext y; change c + (rotLIE g) (y - c) = c + rotVec g (y - c); rfl
    rw [← hheq]; exact hhomeo.measurableEmbedding
  unfold rotatedForce; rw [← hmp.integral_comp hme]
  refine congr_arg _ (funext fun y => ?_)
  change rotatedDensity rho c g (c + rotVec g (y - c)) • _ = _
  unfold rotatedDensity; rw [add_sub_cancel_left, rot_invL, sub_add_cancel]
private noncomputable def nFc (rho : Vec3 → ℝ) (r0 c : Vec3) (g : SO3) : Vec3 :=
  (-(‖c - r0‖ ^ 2 / totalMass rho)) • rotatedForce rho 1 1 r0 c g
private lemma rot_sca (rho : Vec3 → ℝ) (gConst mExt : ℝ) (r0 c : Vec3) (g : SO3) :
    rotatedForce rho gConst mExt r0 c g = (gConst * mExt) • rotatedForce rho 1 1 r0 c g := by
  rw [rForce_int, rForce_int, ← isV]; refine congr_arg _ (funext fun y => ?_)
  unfold newtonField; rw [smul_smul, smul_smul, smul_smul]
  exact congr_arg (fun s : ℝ => s • (c + rotVec g (y - c) - r0)) (by ring)
private lemma rForce_nF {rho : Vec3 → ℝ} (hm : totalMass rho ≠ 0)
    (gConst mExt : ℝ) {r0 c : Vec3} (hcr : c ≠ r0) (g : SO3) :
    rotatedForce rho gConst mExt r0 c g =
      (-(gConst * mExt * totalMass rho / ‖c - r0‖ ^ 2)) • nFc rho r0 c g := by
  have hD : ‖c - r0‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hcr)
  rw [rot_sca, nFc, smul_smul]; congr 1; field_simp [hm, hD]
private lemma nor_eq (rho : Vec3 → ℝ) (r0 c : Vec3) (g : SO3) :
    nFc rho r0 c g = (totalMass rho)⁻¹ • ∫ y : Vec3,
          rho y • ((‖c - r0‖ ^ 2 / ‖c + rotVec g (y - c) - r0‖ ^ 3) •
            (c + rotVec g (y - c) - r0)) := by
  rw [nFc, rForce_int]
  have h1 : -(‖c - r0‖ ^ 2 / totalMass rho) = (totalMass rho)⁻¹ * (-‖c - r0‖ ^ 2) := by ring
  rw [h1, ← smul_smul, ← isV]; refine congr_arg _ (congr_arg _ (funext fun y => ?_))
  unfold newtonField; rw [smul_smul, smul_smul, smul_smul]
  exact congr_arg (fun s : ℝ => s • (c + rotVec g (y - c) - r0)) (by ring)
private lemma kern_bd {r0 c : Vec3} {R : ℝ} (_hR : 0 ≤ R) (_hdist : R < ‖c - r0‖)
    {y : Vec3} (hy : ‖y - c‖ ≤ R) (g : SO3) :
    ‖c - r0‖ - R ≤ ‖c + rotVec g (y - c) - r0‖ ∧ ‖c + rotVec g (y - c) - r0‖ ≤ ‖c - r0‖ + R := by
  have hsplit : c + rotVec g (y - c) - r0 = (c - r0) + rotVec g (y - c) := by abel
  rw [hsplit]
  have hgy : ‖rotVec g (y - c)‖ ≤ R := by rwa [rNm]
  constructor
  · have := norm_sub_le (c - r0) (-(rotVec g (y - c)))
    have h2 := norm_add_le ((c - r0) + rotVec g (y - c)) (-(rotVec g (y - c)))
    simp only [add_neg_cancel_right, norm_neg] at h2; linarith
  · linarith [norm_add_le (c - r0) (rotVec g (y - c))]
private lemma iBF {rho : Vec3 → ℝ} {r0 c : Vec3} {R : ℝ}
    (hint : Integrable rho) (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0)
    (gConst mExt : ℝ) (hR : 0 ≤ R) (hdist : R < ‖c - r0‖) (g : SO3) :
    Integrable (fun y : Vec3 => rho y • newtonField gConst mExt r0 (c + rotVec g (y - c))) := by
  let M : ℝ := |gConst * mExt| / (‖c - r0‖ - R) ^ 2
  have hd : 0 < ‖c - r0‖ - R := by linarith
  have hmeas : Measurable (fun y : Vec3 => newtonField gConst mExt r0 (c + rotVec g (y - c))) := by
    have hs : Measurable (fun y : Vec3 => c + rotVec g (y - c) - r0) :=
      (measurable_const.add ((rotLIE g).continuous.measurable.comp
        (measurable_id.sub measurable_const))).sub measurable_const
    exact ((measurable_const.div (hs.norm.pow_const 3)).neg).smul hs
  refine (cmI hint.norm M).mono' (hint.aestronglyMeasurable.smul hmeas.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_smul]
  by_cases hy : ‖y - c‖ ≤ R
  · have hb := (kern_bd hR hdist hy g).1
    have hn : 0 < ‖c + rotVec g (y - c) - r0‖ := lt_of_lt_of_le hd hb
    have hnf : ‖newtonField gConst mExt r0 (c + rotVec g (y - c))‖ ≤ M := by
      rw [show newtonField gConst mExt r0 (c + rotVec g (y - c)) =
            (-(gConst * mExt / ‖c + rotVec g (y - c) - r0‖ ^ 3)) •
              (c + rotVec g (y - c) - r0) from rfl,
        norm_smul, norm_neg, norm_div, norm_pow, norm_norm, norm_eq_abs]
      have h1 : |gConst * mExt| / ‖c + rotVec g (y - c) - r0‖ ^ 3 * ‖c + rotVec g (y - c) - r0‖ =
          |gConst * mExt| / ‖c + rotVec g (y - c) - r0‖ ^ 2 := by
        field_simp [hn.ne']
      rw [h1]; exact div_le_div_of_nonneg_left (ann _) (pow_pos hd 2) (pl0 (hd.le) hb 2)
    calc |rho y| * ‖newtonField gConst mExt r0 (c + rotVec g (y - c))‖
        = ‖newtonField gConst mExt r0 (c + rotVec g (y - c))‖ * |rho y| := mul_comm _ _
      _ ≤ M * |rho y| := mlr hnf (ann (rho y))
  · simp [hsupp y (lt_of_not_ge hy)]
private lemma nor_inn {rho : Vec3 → ℝ} {r0 c : Vec3} {R : ℝ}
    (hint : Integrable rho) (hnn : ∀ x, 0 ≤ rho x)
    (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0) (hm : 0 < totalMass rho)
    (hR : 0 ≤ R) (hdist : R < ‖c - r0‖) (g : SO3) :
    0 < inner ℝ (nFc rho r0 c g) (outwardUnit c r0) := by
  let D : ℝ := ‖c - r0‖; have hD : 0 < D := lt_of_le_of_lt hR hdist
  let e : Vec3 := outwardUnit c r0
  have he : ‖e‖ = 1 := by simp [e, outwardUnit, norm_smul, ic0 (hD.ne'), D]
  have hint1 := iBF hint hsupp 1 1 hR hdist g; rw [nFc, rForce_int, isl]
  have hcomm : inner ℝ (∫ y : Vec3, rho y • newtonField 1 1 r0 (c + rotVec g (y - c))) e =
      ∫ y : Vec3, inner ℝ (rho y • newtonField 1 1 r0 (c + rotVec g (y - c))) e := by
    have h1 := ((innerSL ℝ e).integral_comp_comm hint1).symm
    rw [icV]; exact h1.trans (integral_congr_ae (of_forall fun y =>
        icV (rho y • newtonField 1 1 r0 (c + rotVec g (y - c))) e))
  rw [hcomm]
  have hmove : -(D ^ 2 / totalMass rho) *
      (∫ y : Vec3, inner ℝ (rho y • newtonField 1 1 r0 (c + rotVec g (y - c))) e) =
      (D ^ 2 / totalMass rho) * ∫ y : Vec3, rho y * (inner ℝ (c + rotVec g (y - c) - r0) e /
            ‖c + rotVec g (y - c) - r0‖ ^ 3) := by
    rw [show -(D ^ 2 / totalMass rho) = (D ^ 2 / totalMass rho) * (-1) by ring,
      mul_assoc, ← icm]
    congr 2; ext y
    simp only [newtonField, one_mul, isl]; ring
  change -(D ^ 2 / totalMass rho) * _ > 0; rw [hmove]
  refine mul_pos (by positivity) ?_
  let cmin : ℝ := (D - R) / (D + R) ^ 3
  have hcmin : 0 < cmin := div_pos (by linarith) (pow_pos (by linarith) 3)
  have hlow : ∀ y : Vec3, cmin * rho y ≤ rho y * (inner ℝ (c + rotVec g (y - c) - r0) e /
          ‖c + rotVec g (y - c) - r0‖ ^ 3) := fun y => by
    by_cases hy : ‖y - c‖ ≤ R
    · obtain ⟨hlo, hhi⟩ := kern_bd hR hdist hy g
      have hn : 0 < ‖c + rotVec g (y - c) - r0‖ := lt_of_lt_of_le (by linarith) hlo
      have hin : D - R ≤ inner ℝ (c + rotVec g (y - c) - r0) e := by
        rw [show c + rotVec g (y - c) - r0 = (c - r0) + rotVec g (y - c) by abel, ial]
        have h1 : inner ℝ (c - r0) e = D := by simp [e, outwardUnit, isr, D]; field_simp [hD.ne']
        have h2 : |inner ℝ (rotVec g (y - c)) e| ≤ R := by
          calc |inner ℝ (rotVec g (y - c)) e|
              ≤ ‖rotVec g (y - c)‖ * ‖e‖ := ain _ _
            _ = ‖y - c‖ := by rw [rNm, he, mul_one]
            _ ≤ R := hy
        linarith [(abs_le.mp h2).1]
      have hfrac : cmin ≤ inner ℝ (c + rotVec g (y - c) - r0) e /
          ‖c + rotVec g (y - c) - r0‖ ^ 3 := by
        calc (D - R) / (D + R) ^ 3 ≤ (D - R) / ‖c + rotVec g (y - c) - r0‖ ^ 3 :=
              div_le_div_of_nonneg_left (by linarith) (pow_pos hn 3)
                (pl0 (hn.le) hhi 3)
          _ ≤ inner ℝ (c + rotVec g (y - c) - r0) e / ‖c + rotVec g (y - c) - r0‖ ^ 3 :=
              div_le_div_of_nonneg_right hin (le_of_lt (pow_pos hn 3))
      rw [mul_comm cmin]; exact mll hfrac (hnn y)
    · simp [hsupp y (lt_of_not_ge hy)]
  have hdX : Integrable (fun y : Vec3 => rho y * (inner ℝ (c + rotVec g (y - c) - r0) e /
          ‖c + rotVec g (y - c) - r0‖ ^ 3)) := by
    have h := (innerSL ℝ e).integrable_comp hint1
    have heq : (fun y : Vec3 => rho y * (inner ℝ (c + rotVec g (y - c) - r0) e /
          ‖c + rotVec g (y - c) - r0‖ ^ 3)) =
        fun y : Vec3 => -(innerSL ℝ e (rho y • newtonField 1 1 r0 (c + rotVec g (y - c)))) := by
      ext y; simp only [innerSL_apply_apply, newtonField, one_mul, isr]
      rw [icV e]; ring
    rw [heq]; exact h.neg
  have hle := integral_mono (cmI hint cmin) hdX hlow
  rw [icm] at hle; exact lt_of_lt_of_le (mul_pos hcmin hm) hle
private lemma con_rot {rho : Vec3 → ℝ} {r0 c : Vec3} {R : ℝ}
    (hint : Integrable rho) (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0)
    (gConst mExt : ℝ) (hR : 0 ≤ R) (hdist : R < ‖c - r0‖) :
    Continuous (rotatedForce rho gConst mExt r0 c) := by
  have hfeq : rotatedForce rho gConst mExt r0 c =
      fun g => ∫ y : Vec3, rho y • newtonField gConst mExt r0 (c + rotVec g (y - c)) :=
    funext fun g => rForce_int rho gConst mExt r0 c g
  rw [hfeq]; let M : ℝ := |gConst * mExt| / (‖c - r0‖ - R) ^ 2
  have hd : 0 < ‖c - r0‖ - R := by linarith
  refine MeasureTheory.continuous_of_dominated
    (bound := fun y : Vec3 => M * ‖rho y‖) ?_ ?_ (cmI hint.norm M) ?_
  · intro g; exact (iBF hint hsupp gConst mExt hR hdist g).aestronglyMeasurable
  · intro g
    filter_upwards with y
    rw [norm_smul]
    by_cases hy : ‖y - c‖ ≤ R
    · have hb := (kern_bd hR hdist hy g).1
      have hn : 0 < ‖c + rotVec g (y - c) - r0‖ := lt_of_lt_of_le hd hb
      rw [show newtonField gConst mExt r0 (c + rotVec g (y - c)) =
            (-(gConst * mExt / ‖c + rotVec g (y - c) - r0‖ ^ 3)) •
              (c + rotVec g (y - c) - r0) from rfl,
        norm_smul, norm_neg, norm_div, norm_pow, norm_norm, norm_eq_abs, norm_eq_abs]
      have h1 : |gConst * mExt| / ‖c + rotVec g (y - c) - r0‖ ^ 3 * ‖c + rotVec g (y - c) - r0‖ =
          |gConst * mExt| / ‖c + rotVec g (y - c) - r0‖ ^ 2 := by
        field_simp [hn.ne']
      rw [h1, mul_comm]
      exact mlr (div_le_div_of_nonneg_left (ann _) (pow_pos hd 2) (pl0 (hd.le) hb 2)) (ann (rho y))
    · simp [hsupp y (lt_of_not_ge hy)]
  · filter_upwards with y
    by_cases hy : ‖y - c‖ ≤ R
    · refine Continuous.const_smul ?_ (rho y)
      unfold newtonField
      have hs : Continuous (fun g : SO3 => c + rotVec g (y - c) - r0) :=
        (continuous_const.add ((cRL _))).sub continuous_const
      refine ((continuous_const.div (hs.norm.pow 3) ?_).neg).smul hs
      intro g; exact pnz 3 (ne_of_gt (lt_of_lt_of_le hd (kern_bd hR hdist hy g).1))
    · simp [hsupp y (lt_of_not_ge hy), continuous_const]
private lemma eCog_nF {rho : Vec3 → ℝ} (hm : 0 < totalMass rho)
    {gConst mExt : ℝ} (hg : 0 < gConst) (hmE : 0 < mExt)
    {r0 c : Vec3} (hcr : c ≠ r0) (g : SO3) :
    effCenterOfGravity rho gConst mExt r0 c g =
      r0 + (‖c - r0‖ / (‖nFc rho r0 c g‖ * sqrt ‖nFc rho r0 c g‖)) • nFc rho r0 c g := by
  let D : ℝ := ‖c - r0‖; have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hcr)
  let u : Vec3 := nFc rho r0 c g; have hmu : 0 < gConst * mExt := mul_pos hg hmE
  unfold effCenterOfGravity newtonFieldInv
  rw [rForce_nF (hm.ne') gConst mExt hcr g, smul_smul]
  have hsc : (totalMass rho)⁻¹ * -(gConst * mExt * totalMass rho / D ^ 2) =
      -(gConst * mExt / D ^ 2) := by
    field_simp [hm.ne']
  have hsc2 : (totalMass rho)⁻¹ • (-(gConst * mExt * totalMass rho / ‖c - r0‖ ^ 2)) • u =
      (-(gConst * mExt / D ^ 2)) • u := by
    rw [smul_smul]; exact congr_arg (· • u) hsc
  change r0 - _ = r0 + (D / (‖u‖ * sqrt ‖u‖)) • u
  simp_rw [show nFc rho r0 c g = u from rfl, hsc2]
  by_cases hu : u = 0
  · simp [hu]
  · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu; have hsu : 0 < sqrt ‖u‖ := sqrt_pos.mpr hun
    have hsmu : 0 < sqrt (gConst * mExt) := sqrt_pos.mpr hmu
    have hnm : ‖-(gConst * mExt / D ^ 2) • u‖ = gConst * mExt / D ^ 2 * ‖u‖ := by
      rw [norm_smul, norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have hsq : sqrt (gConst * mExt / D ^ 2 * ‖u‖) = sqrt (gConst * mExt) / D * sqrt ‖u‖ := by
      rw [sqrt_mul (by positivity), sqrt_div (hmu.le), sqrt_sq (hD.le)]
    rw [hnm, hsq, smul_smul, sub_eq_add_neg, ← neg_smul]
    refine congr_arg (fun s : ℝ => r0 + s • u) ?_
    dsimp only [D] at hD ⊢
    field_simp [hD.ne', hun.ne', hsu.ne', hmu.ne', hsmu.ne']
private lemma eCog_ind {rho : Vec3 → ℝ} (hm : 0 < totalMass rho)
    {gConst mExt : ℝ} (hg : 0 < gConst) (hmE : 0 < mExt)
    {r0 c : Vec3} (hcr : c ≠ r0) (g : SO3) :
    effCenterOfGravity rho gConst mExt r0 c g = effCenterOfGravity rho 1 1 r0 c g := by
  rw [eCog_nF hm hg hmE hcr g, eCog_nF hm zero_lt_one zero_lt_one hcr g]
private lemma cont_eCog {rho : Vec3 → ℝ} {r0 c : Vec3} {R : ℝ}
    (hint : Integrable rho) (hnn : ∀ x, 0 ≤ rho x)
    (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0) (hm : 0 < totalMass rho)
    {gConst mExt : ℝ} (hg : 0 < gConst) (hmE : 0 < mExt)
    (hR : 0 ≤ R) (hdist : R < ‖c - r0‖) :
    Continuous (effCenterOfGravity rho gConst mExt r0 c) := by
  have hcr : c ≠ r0 := fun h => by simp [h] at hdist; linarith
  have hfeq : effCenterOfGravity rho gConst mExt r0 c = fun g => r0 + (‖c - r0‖ /
        (‖nFc rho r0 c g‖ * sqrt ‖nFc rho r0 c g‖)) •
        nFc rho r0 c g :=
    funext fun g => eCog_nF hm hg hmE hcr g
  rw [hfeq]
  have hcu : Continuous (nFc rho r0 c) := Continuous.const_smul (con_rot hint hsupp 1 1 hR hdist)
      (-(‖c - r0‖ ^ 2 / totalMass rho))
  have hun : ∀ g : SO3, 0 < ‖nFc rho r0 c g‖ := fun g => by
    have hpos := nor_inn hint hnn hsupp hm hR hdist g
    by_contra h
    have h0 : nFc rho r0 c g = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt h) (norm_nonneg _))
    simp [h0] at hpos
  exact continuous_const.add ((continuous_const.div (hcu.norm.mul hcu.norm.sqrt)
      fun g => ne_of_gt (mul_pos (hun g) (sqrt_pos.mpr (hun g)))).smul hcu)
private lemma so3_integral_rotatedForce [MeasurableSpace SO3] [BorelSpace SO3] (mu : Measure SO3)
    [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    {rho : Vec3 → ℝ} {r0 c : Vec3} {R : ℝ}
    (hint : Integrable rho)
    (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0) (gConst mExt : ℝ)
    (hR : 0 ≤ R) (hdist : R < ‖c - r0‖) :
    (∫ g : SO3, rotatedForce rho gConst mExt r0 c g ∂mu) =
      totalMass rho • newtonField gConst mExt r0 c := by
  have hcr : c ≠ r0 := fun h => by simp [h] at hdist; linarith
  let M : ℝ := |gConst * mExt| / (‖c - r0‖ - R) ^ 2
  have hd : 0 < ‖c - r0‖ - R := by linarith
  have hprod : Integrable
      (fun p : SO3 × Vec3 => rho p.2 • newtonField gConst mExt r0 (c + rotVec p.1 (p.2 - c)))
      (mu.prod volume) := by
    have hmeas : Measurable
        (fun p : SO3 × Vec3 => newtonField gConst mExt r0 (c + rotVec p.1 (p.2 - c))) := by
      have hs : Measurable (fun p : SO3 × Vec3 => c + rotVec p.1 (p.2 - c) - r0) :=
        (measurable_const.add (cont_rot.measurable.comp
          (measurable_fst.prodMk (measurable_snd.sub measurable_const)))).sub measurable_const
      exact ((measurable_const.div (hs.norm.pow_const 3)).neg).smul hs
    refine ((cmI hint.norm M).comp_snd mu).mono'
      ((hint.comp_snd mu).aestronglyMeasurable.smul hmeas.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_smul]
    by_cases hp : ‖p.2 - c‖ ≤ R
    · have hb := (kern_bd hR hdist hp p.1).1
      have hn : 0 < ‖c + rotVec p.1 (p.2 - c) - r0‖ := lt_of_lt_of_le hd hb
      rw [show newtonField gConst mExt r0 (c + rotVec p.1 (p.2 - c)) =
            (-(gConst * mExt / ‖c + rotVec p.1 (p.2 - c) - r0‖ ^ 3)) •
              (c + rotVec p.1 (p.2 - c) - r0) from rfl,
        norm_smul, norm_neg, norm_div, norm_pow, norm_norm, norm_eq_abs, norm_eq_abs]
      have h1 : |gConst * mExt| / ‖c + rotVec p.1 (p.2 - c) - r0‖ ^ 3 *
          ‖c + rotVec p.1 (p.2 - c) - r0‖ =
          |gConst * mExt| / ‖c + rotVec p.1 (p.2 - c) - r0‖ ^ 2 := by
        field_simp [hn.ne']
      rw [h1, mul_comm]
      exact mlr (div_le_div_of_nonneg_left (ann _) (pow_pos hd 2) (pl0 (hd.le) hb 2))
        (ann (rho p.2))
    · simp [hsupp p.2 (lt_of_not_ge hp)]
  have hfeq : rotatedForce rho gConst mExt r0 c =
      fun g => ∫ y : Vec3, rho y • newtonField gConst mExt r0 (c + rotVec g (y - c)) :=
    funext fun g => rForce_int rho gConst mExt r0 c g
  rw [hfeq]; rw [integral_integral_swap hprod]
  have heval : ∀ y : Vec3,
      (∫ g : SO3, rho y • newtonField gConst mExt r0 (c + rotVec g (y - c)) ∂mu) =
        rho y • newtonField gConst mExt r0 c := fun y => by
    by_cases hy : ‖y - c‖ ≤ R
    · have hlt : ‖y - c‖ < ‖c - r0‖ := lt_of_le_of_lt hy hdist
      rw [isV, so3_orb mu gConst mExt r0 c (y - c) hcr (ne_of_lt hlt), if_pos hlt]
    · simp [hsupp y (lt_of_not_ge hy)]
  simp_rw [heval]; exact iscV rho (newtonField gConst mExt r0 c)
private lemma aCr [MeasurableSpace SO3] [BorelSpace SO3] (mu : Measure SO3)
    [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    {rho : Vec3 → ℝ} {r0 c : Vec3} {R : ℝ}
    (hint : Integrable rho) (hnn : ∀ x, 0 ≤ rho x)
    (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0) (hm : 0 < totalMass rho)
    {gConst mExt : ℝ} (hg : 0 < gConst) (hmE : 0 < mExt)
    (hR : 0 ≤ R) (hdist : R < ‖c - r0‖) :
    avgCenterOfGravity rho gConst mExt r0 c mu - c = radialShift rho c r0 mu • outwardUnit c r0 ∧
    radialShift rho c r0 mu = ‖c - r0‖ * ∫ g : SO3, (inner ℝ (nFc rho r0 c g) (outwardUnit c r0) /
            (‖nFc rho r0 c g‖ * sqrt ‖nFc rho r0 c g‖) - 1) ∂mu := by
  let D : ℝ := ‖c - r0‖; have hD : 0 < D := lt_of_le_of_lt hR hdist
  have hcr : c ≠ r0 := fun h => by simp [h, D] at hD
  let e : Vec3 := outwardUnit c r0
  have he : ‖e‖ = 1 := by simp [e, outwardUnit, norm_smul, ic0 (hD.ne'), D]
  have hce : c - r0 = D • e := by simp [e, outwardUnit, smul_smul, mc0 (hD.ne'), D]
  have hindep : avgCenterOfGravity rho gConst mExt r0 c mu =
      avgCenterOfGravity rho 1 1 r0 c mu := by
    unfold avgCenterOfGravity
    simp_rw [eCog_ind hm hg hmE hcr]
  have hcont1 : Continuous (effCenterOfGravity rho 1 1 r0 c) :=
    cont_eCog hint hnn hsupp hm zero_lt_one zero_lt_one hR hdist
  obtain ⟨h, hhe, hhall⟩ := so3_half e he
  have hcd : ∀ g : SO3, nFc rho r0 c (h * g) = rotVec h (nFc rho r0 c g) := by
    intro g; rw [nFc, nFc, rForce_int, rForce_int, rot_smul]
    congr 1
    have hclm := (rotLIE h).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
      (iBF hint hsupp 1 1 hR hdist g)
    refine Eq.trans ?_ hclm
    refine congr_arg _ (funext fun y => ?_)
    change _ = rotVec h _; rw [rot_smul]; congr 1
    unfold newtonField
    have hv : c + rotVec (h * g) (y - c) - r0 = rotVec h (c + rotVec g (y - c) - r0) := by
      rw [show c + rotVec g (y - c) - r0 = (c - r0) + rotVec g (y - c) by abel,
        show c + rotVec (h * g) (y - c) - r0 = (c - r0) + rotVec (h * g) (y - c) by abel,
        rot_add, hce, rot_smul, hhe, rot_mul]
    rw [hv, rNm, rot_smul]
  have haB : ∀ g : SO3, effCenterOfGravity rho 1 1 r0 c g - c =
        (D / (‖nFc rho r0 c g‖ * sqrt ‖nFc rho r0 c g‖)) •
          nFc rho r0 c g - D • e := fun g => by
    rw [eCog_nF hm zero_lt_one zero_lt_one hcr g]
    change r0 + (D / (‖nFc rho r0 c g‖ * sqrt ‖nFc rho r0 c g‖)) • nFc rho r0 c g - c = _
    rw [← hce]; abel
  have haT : Integrable (fun g : SO3 => effCenterOfGravity rho 1 1 r0 c g - c) mu :=
    (hcont1.sub continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  let V : Vec3 := avgCenterOfGravity rho 1 1 r0 c mu - c
  have hfB : V = ∫ g : SO3, (effCenterOfGravity rho 1 1 r0 c g - c) ∂mu := by
    rw [isubV (iSO3V hcont1) (integrable_const c)]
    simp [V, avgCenterOfGravity]
  have hrotV : rotVec h V = V := by
    have hclm := ((rotLIE h).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
      haT).symm
    rw [hfB]; refine hclm.trans ?_
    have hpt : ∀ g : SO3, rotVec h (effCenterOfGravity rho 1 1 r0 c g - c) =
          effCenterOfGravity rho 1 1 r0 c (h * g) - c := fun g => by
      rw [haB g, haB (h * g), hcd g, rNm, rot_sub, rot_smul, rot_smul, hhe]
    refine (integral_congr_ae (of_forall hpt)).trans ?_
    have hmp : MeasurePreserving (fun g : SO3 => h * g) mu mu :=
      ⟨(continuous_const_mul h).measurable, map_mul_left_eq_self mu h⟩
    exact hmp.integral_comp (Homeomorph.mulLeft h).measurableEmbedding
      (fun g : SO3 => effCenterOfGravity rho 1 1 r0 c g - c)
  have hgL : V = (inner ℝ V e) • e := by
    have hfix := hhall V; rw [hrotV] at hfix
    have h2 : (2 : ℝ) • V = (2 * inner ℝ V e) • e := by
      rw [two_smul]
      calc V + V = (2 * inner ℝ V e) • e - V + V := by nth_rw 1 [hfix]
        _ = (2 * inner ℝ V e) • e := sub_add_cancel _ _
    simpa [smul_smul] using congr_arg (fun w : Vec3 => (1 / 2 : ℝ) • w) h2
  refine ⟨by rw [hindep]; exact hgL, ?_⟩
  change inner ℝ V e = _; rw [hfB]
  have hcomm : inner ℝ (∫ g : SO3, (effCenterOfGravity rho 1 1 r0 c g - c) ∂mu) e =
      ∫ g : SO3, inner ℝ (effCenterOfGravity rho 1 1 r0 c g - c) e ∂mu := by
    have := (innerSL ℝ e).integral_comp_comm haT; simpa [icV] using this.symm
  rw [hcomm, ← icm]; congr 1; ext g
  rw [haB g, isL, isl, isl, isn, he]
  ring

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
  refine ⟨⟨fun x hx => ⟨new_ne hg hmE hx, nF_linv hg hmE r0 hx⟩,
    fun w hw => ⟨newtonFieldInv_ne hg hmE hw, new_rig hg hmE r0 hw⟩⟩, ?_, ?_⟩
  · intro rho c R hint hnn hsupp hm hR hdist
    have hcr : c ≠ r0 := fun h => by simp [h] at hdist; linarith
    have hfJ : ∀ g : SO3, rotatedForce rho gConst mExt r0 c g ≠ 0 := fun g => by
      rw [rForce_nF (hm.ne') gConst mExt hcr g]
      have hpos := nor_inn hint hnn hsupp hm hR hdist g
      have hhu : nFc rho r0 c g ≠ 0 := fun h0 => by simp [h0] at hpos
      have hD : 0 < ‖c - r0‖ := lt_of_le_of_lt hR hdist
      exact smul_ne_zero (neg_ne_zero.mpr (by positivity)) hhu
    have huniq : ∀ (g : SO3) (cg : Vec3), IsEffCenterOfGravity rho gConst mExt r0 c g cg ↔
          cg = effCenterOfGravity rho gConst mExt r0 c g := fun g cg => by
      have hfP : (totalMass rho)⁻¹ • rotatedForce rho gConst mExt r0 c g ≠ 0 :=
        smul_ne_zero (inv_ne_zero (hm.ne')) (hfJ g)
      constructor
      · rintro ⟨hcg, heq⟩
        unfold effCenterOfGravity; rw [heq, smul_smul, ic0 (hm.ne'), one_smul,
          nF_linv hg hmE r0 hcg]
      · rintro rfl; refine ⟨newtonFieldInv_ne hg hmE hfP, ?_⟩
        unfold effCenterOfGravity; rw [new_rig hg hmE r0 hfP, smul_smul, mc0 (hm.ne'), one_smul]
    have hcont : Continuous (effCenterOfGravity rho gConst mExt r0 c) :=
      cont_eCog hint hnn hsupp hm hg hmE hR hdist
    have hintC : Integrable (effCenterOfGravity rho gConst mExt r0 c) mu := (iSO3V hcont)
    have hFavg := so3_integral_rotatedForce mu hint hsupp gConst mExt hR hdist
    have hcF : newtonFieldInv gConst mExt r0
        ((totalMass rho)⁻¹ • ∫ g : SO3, rotatedForce rho gConst mExt r0 c g ∂mu) = c := by
      rw [hFavg, smul_smul, ic0 (hm.ne'), one_smul, nF_linv hg hmE r0 hcr]
    have hunif : ∀ g0 : Vec3,
        (∫ x : Vec3, rotatedDensity rho c 1 x • g0) = totalMass rho • g0 := fun g0 => by
      have : (fun x : Vec3 => rotatedDensity rho c 1 x) = rho := by
        ext x; simp [rotatedDensity, rot_one]
      simp_rw [congr_fun this]; exact iscV rho g0
    have hrad := aCr mu hint hnn hsupp hm hg hmE hR hdist
    have hindep : avgCenterOfGravity rho gConst mExt r0 c mu =
        avgCenterOfGravity rho 1 1 r0 c mu := by
      unfold avgCenterOfGravity
      simp_rw [eCog_ind hm hg hmE hcr]
    have hscale : ∀ alpha : ℝ, 0 < alpha →
        avgCenterOfGravity (fun x => alpha * rho x) gConst mExt r0 c mu =
          avgCenterOfGravity rho gConst mExt r0 c mu := fun alpha ha => by
      unfold avgCenterOfGravity
      refine congr_arg _ (funext fun g => ?_)
      unfold effCenterOfGravity
      have htm : totalMass (fun x => alpha * rho x) = alpha * totalMass rho :=
        icm alpha rho
      have hrf : rotatedForce (fun x => alpha * rho x) gConst mExt r0 c g =
          alpha • rotatedForce rho gConst mExt r0 c g := by
        unfold rotatedForce rotatedDensity
        simp_rw [mul_smul]; exact isV alpha _
      rw [htm, hrf, smul_smul]
      have hsc : (alpha * totalMass rho)⁻¹ * alpha = (totalMass rho)⁻¹ := by
        field_simp [ha.ne', hm.ne']
      rw [hsc]
    have hsph : (∀ (h : SO3) (x : Vec3), rho (c + rotVec h (x - c)) = rho x) →
        (∀ g : SO3, effCenterOfGravity rho gConst mExt r0 c g = c) ∧
        avgCenterOfGravity rho gConst mExt r0 c mu = c := fun hinv => by
      have hpt : ∀ g : SO3, effCenterOfGravity rho gConst mExt r0 c g = c := fun g => by
        have hF : rotatedForce rho gConst mExt r0 c g =
            totalMass rho • newtonField gConst mExt r0 c := by
          unfold rotatedForce
          have hden : rotatedDensity rho c g = rho := by
            ext x; unfold rotatedDensity; rw [add_comm _ c]; exact hinv g⁻¹ x
          rw [hden]; exact sRd rho gConst mExt r0 c R hint hsupp hinv hdist
        unfold effCenterOfGravity; rw [hF, smul_smul, ic0 (hm.ne'), one_smul, nF_linv hg hmE r0 hcr]
      refine ⟨hpt, ?_⟩
      unfold avgCenterOfGravity
      simp [hpt]
    exact ⟨hfJ, huniq, hcont, hintC, hFavg, hcF, hunif, hrad.1, hindep, hscale, hsph⟩
  · intro c R0 r rhop rhoK hR0 hr hrhop hdist hintK hnnK hsuppK hmK hradK
    let K : Set Vec3 := closedBall c R0
    have hball : paintBody K r = closedBall c (R0 + r) := by
      rw [pBm isClosed_closedBall (hr.le)]
      ext x
      constructor
      · rintro ⟨y, hy, b, hb, rfl⟩
        rw [mem_closedBall, dist_eq_norm] at hy hb ⊢; rw [sub_zero] at hb
        calc ‖y + b - c‖ = ‖(y - c) + b‖ := by congr 1; abel
          _ ≤ ‖y - c‖ + ‖b‖ := norm_add_le _ _
          _ ≤ R0 + r := add_le_add hy hb
      · intro hx; rw [mem_closedBall, dist_eq_norm] at hx
        by_cases hxK : ‖x - c‖ ≤ R0
        · exact ⟨x, by simpa [K, mem_closedBall, dist_eq_norm] using hxK,
            0, mem_closedBall_self (hr.le), (add_zero x).symm⟩
        · have hgt : R0 < ‖x - c‖ := lt_of_not_ge hxK; have hpos : 0 < ‖x - c‖ := lt_trans hR0 hgt
          let t : ℝ := R0 / ‖x - c‖; refine ⟨c + t • (x - c), ?_, (1 - t) • (x - c), ?_, ?_⟩
          · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              norm_eq_abs, abs_of_pos (by positivity)]
            simp [t, div_mul_cancel₀ _ (hpos.ne')]
          · rw [mem_closedBall, dist_zero_right, norm_smul, norm_eq_abs]
            have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hpos).mpr (hgt.le))
            rw [abs_of_nonneg h1t, sub_mul, one_mul]
            simp only [t, div_mul_cancel₀ _ (hpos.ne')]; linarith
          · rw [sub_smul, one_smul]; abel
    have hhs : K.Nonempty := ⟨c, mem_closedBall_self (hR0.le)⟩
    have h1 := parallel_body_and_centroid_shift K rhoK r rhop (kCB c R0)
      hhs hr hintK hnnK hsuppK hmK hrhop
    let rhoG := paintDensity K r rhoK rhop
    have hsuppG : ∀ x, R0 + r < ‖x - c‖ → rhoG x = 0 := fun x hx => h1.2.2.2.2.2.2.2.2.1 x (by
        rw [hball, mem_closedBall, dist_eq_norm]; linarith)
    have hmG : 0 < totalMass rhoG := by
      rw [h1.2.2.2.2.2.2.2.2.2.1]; linarith [mul_pos hrhop h1.2.2.2.2.2.1]
    have hradG : ∀ (h : SO3) (x : Vec3), rhoG (c + rotVec h (x - c)) = rhoG x := fun h x => by
      have hbi : c + rotVec h (x - c) ∈ K ↔ x ∈ K := by simp [K, mem_closedBall, dist_eq_norm, rNm]
      have heP : c + rotVec h (x - c) ∈ paintBody K r ↔ x ∈ paintBody K r := by
        simp [hball, mem_closedBall, dist_eq_norm, rNm]
      unfold rhoG paintDensity
      have hmd : c + rotVec h (x - c) ∈ paintBody K r \ K ↔ x ∈ paintBody K r \ K :=
        and_congr heP (not_congr hbi)
      by_cases hxK : x ∈ K
      · have h1 : x ∉ paintBody K r \ K := fun hh => hh.2 hxK
        have h2 : c + rotVec h (x - c) ∉ paintBody K r \ K := mt hmd.mp h1
        simp [hxK, hbi.mpr hxK, h1, h2, hradK h x]
      · have hnk : c + rotVec h (x - c) ∉ K := mt hbi.mp hxK
        by_cases hxd : x ∈ paintBody K r \ K
        · simp [hxK, hnk, hxd, hmd.mpr hxd]
        · simp [hxK, hnk, hxd, mt hmd.mp hxd]
    have hsph : (∀ g : SO3, effCenterOfGravity rhoG gConst mExt r0 c g = c) := fun g => by
      have hcr : c ≠ r0 := fun hc => by simp [hc] at hdist; linarith
      have hF : rotatedForce rhoG gConst mExt r0 c g =
          totalMass rhoG • newtonField gConst mExt r0 c := by
        unfold rotatedForce
        have hden : rotatedDensity rhoG c g = rhoG := by
          ext x; unfold rotatedDensity; rw [add_comm _ c]; exact hradG g⁻¹ x
        rw [hden]; exact sRd rhoG gConst mExt r0 c (R0 + r) h1.2.2.2.2.2.2.1 hsuppG hradG hdist
      unfold effCenterOfGravity; rw [hF, smul_smul, ic0 (hmG.ne'), one_smul, nF_linv hg hmE r0 hcr]
    change (∫ g : SO3, effCenterOfGravity rhoG gConst mExt r0 c g ∂mu) = c; simp_rw [hsph]; simp

/-! ### 4: Universal quadrupole-dipole asymptotic `c_3(rho, c) / D^3` -/
private def hEv : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: as, w => a + w * hEv as w
private noncomputable def hBH : List ℝ → ℝ
  | [] => 0
  | a :: as => |a| + (1 / 2 : ℝ) * hBH as
private lemma abs_hor {w : ℝ} (hw : |w| ≤ 1 / 2) : ∀ cs : List ℝ, |hEv cs w| ≤ hBH cs
  | [] => by simp [hEv, hBH]
  | a :: as => by
    have hrec := abs_hor hw as
    calc |a + w * hEv as w| ≤ |a| + |w * hEv as w| := abs_add_le _ _
      _ = |a| + |w| * |hEv as w| := by rw [abs_mul]
      _ ≤ |a| + (1 / 2 : ℝ) * hBH as := by
          have h1 := mlr hw (ann (hEv as w))
          have h2 := mll hrec one_half_pos.le
          linarith
private noncomputable def qP4 (w : ℝ) : ℝ :=
  1 - 3 / 2 * w + 15 / 8 * w ^ 2 - 35 / 16 * w ^ 3 + 315 / 128 * w ^ 4
private noncomputable def qP6 (w : ℝ) : ℝ := qP4 w - 693 / 256 * w ^ 5 + 3003 / 1024 * w ^ 6
private noncomputable def hP4 (w : ℝ) : ℝ :=
  1 - 3 / 4 * w + 21 / 32 * w ^ 2 - 77 / 128 * w ^ 3 + 1155 / 2048 * w ^ 4
private noncomputable def hP6 (w : ℝ) : ℝ := hP4 w - 4389 / 8192 * w ^ 5 + 33649 / 65536 * w ^ 6
private noncomputable def iP6 (w : ℝ) : ℝ :=
  1 - 2 * w + 3 * w ^ 2 - 4 * w ^ 3 + 5 * w ^ 4 - 6 * w ^ 5 + 7 * w ^ 6
private noncomputable def sQ6C : List ℝ :=
  [(6435 / 1024 : ℝ), (45045 / 16384 : ℝ), (-5005 / 8192 : ℝ), (9009 / 32768 : ℝ),
   (-20475 / 131072 : ℝ), (105105 / 1048576 : ℝ), (-72765 / 1048576 : ℝ),
   (10405395 / 1048576 : ℝ), (9018009 / 1048576 : ℝ)]
private noncomputable def sH2C : List ℝ :=
  [(-282051 / 131072 : ℝ), (6864165 / 4194304 : ℝ), (-10251241 / 8388608 : ℝ),
   (14531979 / 16777216 : ℝ), (-147685461 / 268435456 : ℝ), (1132255201 / 4294967296 : ℝ)]
private lemma inv32_q6 {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |1 / ((1 + w) * sqrt (1 + w)) - qP6 w| ≤ 128 * |w| ^ 7 := by
  have hw1 := abs_le.mp hw; have hpos : 0 < 1 + w := by linarith
  have hsq : sqrt (1 + w) ^ 2 = 1 + w := sq_sqrt (hpos.le)
  let a : ℝ := 1 / ((1 + w) * sqrt (1 + w)); let b : ℝ := qP6 w
  have had : 0 < a := by positivity
  have hcb : 1 / 2 ≤ b := by
    dsimp only [b, qP6, qP4]
    have h4 : 0 ≤ w ^ 4 := Even.pow_nonneg ⟨2, rfl⟩ w
    have h6 : 0 ≤ w ^ 6 := Even.pow_nonneg ⟨3, rfl⟩ w
    have h1 : w ^ 3 ≤ (1 / 2 : ℝ) * w ^ 2 := by rw [pow_succ']; exact mlr hw1.2 (s0n w)
    have h2 : w ^ 5 ≤ (1 / 2 : ℝ) * w ^ 4 := by rw [pow_succ']; exact mlr hw1.2 h4
    linarith [s0n (w - 768 / 1367), s0n (w ^ 2 - 1 / 4)]
  have ha2 : (1 + w) ^ 3 * a ^ 2 = 1 := by
    dsimp only [a]
    have hden : ((1 + w) * sqrt (1 + w)) ^ 2 = (1 + w) ^ 3 := by rw [mul_pow, hsq]; ring
    rw [one_div, inv_pow, hden, mc0 (by positivity)]
  have hrem : (1 + w) ^ 3 * b ^ 2 - 1 = w ^ 7 * hEv sQ6C w := by
    dsimp only [b, qP6, qP4, sQ6C, hEv]; ring
  have hsc : |hEv sQ6C w| ≤ 8 := by
    have s (b : ℝ) {a r : ℝ} {cs : List ℝ} (ha : |a| ≤ b) (hr : hBH cs ≤ r) :
        hBH (a :: cs) ≤ b + r / 2 := by dsimp only [hBH]; linarith only [ha, hr]
    have r0 : hBH [] ≤ 0 := by dsimp only [hBH]; exact le_rfl
    have ht : hBH [(-20475 / 131072 : ℝ), 105105 / 1048576, -72765 / 1048576,
        10405395 / 1048576, 9018009 / 1048576] ≤ 9 / 4 :=
      (s (1 / 4) (by norm_num) (s (1 / 8) (by norm_num) (s (1 / 8) (by norm_num)
        (s 10 (by norm_num) (s 9 (by norm_num) r0))))).trans (by norm_num)
    exact (abs_hor hw sQ6C).trans ((s (503 / 80) (by norm_num) (s (11 / 4) (by norm_num)
      (s (5 / 8) (by norm_num) (s (5 / 16) (by norm_num) ht)))).trans (by norm_num))
  have hprod : |(1 + w) ^ 3 * b ^ 2 - 1| ≤ 8 * |w| ^ 7 := by
    rw [hrem, abs_mul, abs_pow, mul_comm]
    exact mlr hsc (pnn (ann w) 7)
  have hfac : (1 + w) ^ 3 * b ^ 2 - 1 = (1 + w) ^ 3 * (a + b) * (b - a) := by
    calc (1 + w) ^ 3 * b ^ 2 - 1 = (1 + w) ^ 3 * b ^ 2 - (1 + w) ^ 3 * a ^ 2 := by rw [ha2]
      _ = (1 + w) ^ 3 * (a + b) * (b - a) := by ring
  have hlow : (1 / 16 : ℝ) ≤ (1 + w) ^ 3 * (a + b) := by
    have hc : (1 / 8 : ℝ) ≤ (1 + w) ^ 3 :=
      (show (1 / 8 : ℝ) = (1 / 2) ^ 3 by norm_num).trans_le
        (pl0 (by norm_num) (by linarith) 3)
    exact (show (1 / 16 : ℝ) = 1 / 8 * (1 / 2) by norm_num).trans_le
      (mul_le_mul hc (by linarith) (by norm_num) (by positivity))
  rw [hfac, abs_mul, abs_of_pos (by linarith), abs_sub_comm] at hprod
  linarith [mlr hlow (ann (a - b))]
private lemma inv32_q4 {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |1 / ((1 + w) * sqrt (1 + w)) - qP4 w| ≤ 133 * |w| ^ 5 := by
  have h6 := inv32_q6 hw; have hdiff : |qP6 w - qP4 w| ≤ (9 / 2 : ℝ) * |w| ^ 5 := by
    have heq : qP6 w - qP4 w = w ^ 5 * (-693 / 256 + 3003 / 1024 * w) := by simp only [qP6]; ring
    rw [heq, abs_mul, abs_pow, mul_comm]; refine mlr ?_ (by positivity)
    have := abs_le.mp hw
    rw [abs_le]; constructor <;> linarith
  have hw2 : |w| ^ 2 ≤ 1 / 4 := (pl0 (ann w) hw 2).trans_eq (by norm_num)
  have h7 : 128 * |w| ^ 7 ≤ 32 * |w| ^ 5 := by
    have := mll hw2 (pnn (ann w) 5)
    rw [← pow_add] at this; linarith
  have htri := abs_sub_le (1 / ((1 + w) * sqrt (1 + w))) (qP6 w) (qP4 w)
  linarith [pnn (ann w) 5]
private lemma inv34_h6 {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |1 / (sqrt (1 + w) * sqrt (sqrt (1 + w))) - hP6 w| ≤ 192 * |w| ^ 7 := by
  have hw1 := abs_le.mp hw; have hpos : 0 < 1 + w := by linarith only [hw1.1]
  let a : ℝ := 1 / (sqrt (1 + w) * sqrt (sqrt (1 + w))); let b : ℝ := hP6 w
  have ha2 : a ^ 2 = 1 / ((1 + w) * sqrt (1 + w)) := by
    dsimp only [a]; rw [div_pow, one_pow, mul_pow, sq_sqrt hpos.le, sq_sqrt (sqrt_nonneg _)]
  have ha12 : (1 / 2 : ℝ) ≤ a := by
    have h1 : (1 / 4 : ℝ) ≤ a ^ 2 := by
      rw [ha2, div_le_div_iff₀ (by norm_num) (mul_pos hpos (sqrt_pos.mpr hpos)), one_mul]
      have hs : sqrt (1 + w) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hw1.2]⟩
      exact (mul_le_mul (by linarith only [hw1.2] : 1 + w ≤ 3 / 2) hs (sqrt_nonneg _)
        (by norm_num)).trans (by norm_num)
    exact le_of_sq_le_sq ((show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num).trans_le h1)
      (one_div_nonneg.mpr (mnn (sqrt_nonneg _) (sqrt_nonneg _)))
  have hcb : (1 / 2 : ℝ) ≤ b := by
    dsimp only [b, hP6, hP4]
    have h3 : w ^ 3 ≤ 1 / 8 := (le_abs_self _).trans ((abs_pow w 3).trans_le
      ((pl0 (ann w) hw 3).trans_eq (by norm_num : (1 / 2 : ℝ) ^ 3 = 1 / 8)))
    have h5 : w ^ 5 ≤ 1 / 32 := (le_abs_self _).trans ((abs_pow w 5).trans_le
      ((pl0 (ann w) hw 5).trans_eq (by norm_num : (1 / 2 : ℝ) ^ 5 = 1 / 32)))
    have h4 : 0 ≤ w ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact s0n _
    have h6 : 0 ≤ w ^ 6 := by rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul]; exact s0n _
    linarith only [hw1.2, h3, h5, s0n w, h4, h6]
  have hrem : qP6 w - b ^ 2 = -(w ^ 7 * hEv sH2C w) := by
    dsimp only [b, hP6, hP4, qP6, qP4, sH2C, hEv]; ring
  have hsc : |hEv sH2C w| ≤ 4 :=
    (abs_hor hw sH2C).trans (by dsimp only [sH2C, hBH]; norm_num)
  have hb2 : |qP6 w - b ^ 2| ≤ 4 * |w| ^ 7 := by
    rw [hrem, abs_neg, abs_mul, abs_pow, mul_comm]; exact mlr hsc (pnn (ann w) 7)
  have hd : |a ^ 2 - b ^ 2| ≤ 192 * |w| ^ 7 := by
    rw [show a ^ 2 - b ^ 2 = (a ^ 2 - qP6 w) + (qP6 w - b ^ 2) by ring, ha2]
    exact (abAU (inv32_q6 hw) hb2).trans (mlr (by norm_num) (pnn (ann w) 7))
  have hab : (1 : ℝ) ≤ a + b := by linarith only [ha12, hcb]
  refine le_trans ?_ hd; rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul,
    abs_of_pos (zero_lt_one.trans_le hab)]
  simpa only [one_mul] using mlr hab (ann (a - b))
private lemma inv34_h4 {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |1 / (sqrt (1 + w) * sqrt (sqrt (1 + w))) - hP4 w| ≤ 194 * |w| ^ 5 := by
  have h6 := inv34_h6 hw; have hdiff : |hP6 w - hP4 w| ≤ |w| ^ 5 := by
    have heq : hP6 w - hP4 w = w ^ 5 * (-4389 / 8192 + 33649 / 65536 * w) := by
      simp only [hP6]; ring
    rw [heq, abs_mul, abs_pow]
    refine (mll ?_ (by positivity)).trans_eq (mul_one _)
    have := abs_le.mp hw
    rw [abs_le]; constructor <;> linarith
  have hw2 : |w| ^ 2 ≤ 1 / 4 := (pl0 (ann w) hw 2).trans_eq (by norm_num)
  have h7 : 192 * |w| ^ 7 ≤ 48 * |w| ^ 5 := by
    have := mll hw2 (pnn (ann w) 5)
    rw [← pow_add] at this; linarith
  have htri := abs_sub_le (1 / (sqrt (1 + w) * sqrt (sqrt (1 + w)))) (hP6 w) (hP4 w)
  linarith [pnn (ann w) 5]
private lemma inv2_i6 {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |1 / (1 + w) ^ 2 - iP6 w| ≤ 48 * |w| ^ 7 := by
  have hw1 := abs_le.mp hw; have h1w : (1 / 4 : ℝ) ≤ (1 + w) ^ 2 :=
    (show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num).trans_le
      (pl0 (by norm_num) (by linarith) 2)
  have hpos : 0 < (1 + w) ^ 2 := by linarith
  have hrem : 1 - (1 + w) ^ 2 * iP6 w = -(w ^ 7 * (8 + 7 * w)) := by simp only [iP6]; ring
  have h1wne : 1 + w ≠ 0 := by linarith
  have hsub : 1 / (1 + w) ^ 2 - iP6 w = (1 - (1 + w) ^ 2 * iP6 w) / (1 + w) ^ 2 := by
    field_simp [h1wne]
  rw [hsub, hrem, abs_div, abs_neg, abs_mul, abs_pow, abs_of_pos hpos, div_le_iff₀ hpos]
  have h87 : |8 + 7 * w| ≤ 12 := (abA le_rfl (abM 7 hw)).trans (by norm_num)
  have hnum := (mll h87 (pnn (ann w) 7)).trans_eq (mul_comm _ _)
  have hc : (1 / 4 : ℝ) ≤ (1 + w) ^ 2 :=
    (show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num).trans_le
      (pl0 (by norm_num) (by linarith) 2)
  linarith [mll hc (ann (1 / (1 + w) ^ 2 - iP6 w)), mll hc (pnn (ann w) 7)]
private noncomputable def rP4 (x s : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * x + 3 / 8 * x ^ 2 - 3 / 4 * s - 5 / 16 * x ^ 3 + 15 / 8 * x * s +
    35 / 128 * x ^ 4 - 105 / 32 * x ^ 2 * s + 21 / 32 * s ^ 2
private lemma rad_app {e d : Vec3} (he : ‖e‖ = 1) (hd : ‖d‖ ≤ 1 / 8) :
    |inner ℝ (e + d) e / (‖e + d‖ * sqrt ‖e + d‖) - 1 -
        rP4 (inner ℝ d e) (‖d‖ ^ 2 - (inner ℝ d e) ^ 2)| ≤
      60000 * ‖d‖ ^ 5 := by
  let x : ℝ := inner ℝ d e; let s : ℝ := ‖d‖ ^ 2 - x ^ 2; let r : ℝ := ‖d‖ ^ 2
  let w : ℝ := 2 * x + r; have hdn : 0 ≤ ‖d‖ := norm_nonneg d
  have heN : |x| ≤ ‖d‖ := by simpa [x, he] using ain d e
  have hbO : |w| ≤ 3 * ‖d‖ := (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_pos (zero_lt_two' ℝ), abs_of_nonneg (s0n ‖d‖), sq]
    linarith [mlr (hd.trans (by norm_num : (1 / 8 : ℝ) ≤ 1)) hdn])
  have hal : |w| ≤ 1 / 2 := by linarith
  have hdV : ‖e + d‖ ^ 2 = 1 + w := by rw [norm_add_sq_real, he, icV d e]; simp only [w, x, r]; ring
  have hdL : ‖e + d‖ = sqrt (1 + w) := by rw [← sqrt_sq (norm_nonneg (e + d)), hdV]
  have hin : inner ℝ (e + d) e = 1 + x := by rw [ial, isn, he]; simp only [x]; ring
  rw [hin, hdL]; have h1 := inv34_h4 hal
  have h1x : |1 + x| ≤ 9 / 8 := (abA le_rfl (heN.trans hd)).trans (by norm_num)
  have hpart1 : |(1 + x) / (sqrt (1 + w) * sqrt (sqrt (1 + w))) -
      (1 + x) * hP4 w| ≤ 54000 * ‖d‖ ^ 5 := by
    rw [div_eq_mul_one_div, ← mul_sub, abs_mul]
    have hw5 : |w| ^ 5 ≤ 243 * ‖d‖ ^ 5 :=
      (pl0 (ann w) hbO 5).trans_eq (by ring)
    calc |1 + x| * |1 / (sqrt (1 + w) * sqrt (sqrt (1 + w))) - hP4 w|
        ≤ (9 / 8 : ℝ) * (194 * (243 * ‖d‖ ^ 5)) :=
          mul_le_mul h1x (h1.trans (by linarith)) (ann _) (by norm_num)
      _ ≤ 54000 * ‖d‖ ^ 5 := by linarith [pnn hdn 5]
  have hpart2 : |(1 + x) * hP4 w - 1 - rP4 x s| ≤ 6000 * ‖d‖ ^ 5 := by
    have hpoly : (1 + x) * hP4 w - 1 - rP4 x s =
        r ^ 3 * (-77 / 128) + r ^ 4 * (1155 / 2048) + x * r ^ 2 * (-189 / 64) +
        x * r ^ 3 * (1001 / 256) + x * r ^ 4 * (1155 / 2048) + x ^ 2 * r ^ 2 * (2541 / 256) +
        x ^ 2 * r ^ 3 * (1155 / 256) + x ^ 3 * r * (693 / 64) + x ^ 3 * r ^ 2 * (3465 / 256) +
        x ^ 4 * r * (1155 / 64) + x ^ 5 * (1155 / 128) := by
      simp only [w, s, r, hP4, rP4]; ring
    have hm (p q : ℕ) (c : ℝ) (hpq : 5 ≤ p + 2 * q) : |x ^ p * r ^ q * c| ≤ |c| * ‖d‖ ^ 5 := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (s0n ‖d‖), mul_comm _ |c|]
      refine mll ?_ (ann c)
      calc |x| ^ p * (‖d‖ ^ 2) ^ q ≤ ‖d‖ ^ p * (‖d‖ ^ 2) ^ q :=
            mlr (pl0 (ann x) heN p) (by positivity)
        _ = ‖d‖ ^ 5 * ‖d‖ ^ (p + 2 * q - 5) := by
            rw [← pow_mul, ← pow_add, ← pow_add, Nat.add_sub_of_le hpq]
        _ ≤ ‖d‖ ^ 5 * 1 := mll
            (pow_le_one₀ hdn (hd.trans (by norm_num))) (pnn hdn 5)
        _ = ‖d‖ ^ 5 := mul_one _
    have hmn (p q : ℕ) (c : ℝ) (hc : 0 ≤ c) (hpq : 5 ≤ p + 2 * q) :
        |x ^ p * r ^ q * -c| ≤ c * ‖d‖ ^ 5 := by
      have h := hm p q (-c) hpq; rwa [abs_neg, abs_of_nonneg hc] at h
    have hmp (p q : ℕ) (c : ℝ) (hc : 0 ≤ c) (hpq : 5 ≤ p + 2 * q) :
        |x ^ p * r ^ q * c| ≤ c * ‖d‖ ^ 5 := by
      have h := hm p q c hpq; rwa [abs_of_nonneg hc] at h
    have t1 : |r ^ 3 * (-77 / 128)| ≤ (77 / 128 : ℝ) * ‖d‖ ^ 5 := by
      simpa only [pow_zero, one_mul, neg_div] using hmn 0 3 (77 / 128) (q0 77 128) (bL rfl)
    have t2 : |r ^ 4 * (1155 / 2048)| ≤ (1155 / 2048 : ℝ) * ‖d‖ ^ 5 := by
      simpa only [pow_zero, one_mul] using hmp 0 4 (1155 / 2048) (q0 1155 2048) (bL rfl)
    have t3 : |x * r ^ 2 * (-189 / 64)| ≤ (189 / 64 : ℝ) * ‖d‖ ^ 5 := by
      simpa only [pow_one, neg_div] using hmn 1 2 (189 / 64) (q0 189 64) (bL rfl)
    have t4 : |x * r ^ 3 * (1001 / 256)| ≤ (1001 / 256 : ℝ) * ‖d‖ ^ 5 := by
      simpa only [pow_one] using hmp 1 3 (1001 / 256) (q0 1001 256) (bL rfl)
    have t5 : |x * r ^ 4 * (1155 / 2048)| ≤ (1155 / 2048 : ℝ) * ‖d‖ ^ 5 := by
      simpa only [pow_one] using hmp 1 4 (1155 / 2048) (q0 1155 2048) (bL rfl)
    have t6 := hmp 2 2 (2541 / 256) (q0 2541 256) (bL rfl)
    have t7 := hmp 2 3 (1155 / 256) (q0 1155 256) (bL rfl)
    have ht8 : |x ^ 3 * r * (693 / 64)| ≤ (693 / 64 : ℝ) * ‖d‖ ^ 5 := by
      simpa only [pow_one] using hmp 3 1 (693 / 64) (q0 693 64) (bL rfl)
    have t9 := hmp 3 2 (3465 / 256) (q0 3465 256) (bL rfl)
    have ht10 : |x ^ 4 * r * (1155 / 64)| ≤ (1155 / 64 : ℝ) * ‖d‖ ^ 5 := by
      simpa only [pow_one] using hmp 4 1 (1155 / 64) (q0 1155 64) (bL rfl)
    have t11 : |x ^ 5 * (1155 / 128)| ≤ (1155 / 128 : ℝ) * ‖d‖ ^ 5 := by
      simpa only [pow_zero, mul_one] using hmp 5 0 (1155 / 128) (q0 1155 128) (bL rfl)
    have u1 := abAU (abAU (abAU t1 t2) t3) t4
    have u2 := abAU (abAU (abAU (abAU u1 t5) t6) t7) ht8
    rw [hpoly]; exact (abAU (abAU (abAU u2 t9) ht10) t11).trans
      (mlr (by norm_num) (pnn hdn 5))
  have htri : |(1 + x) / (sqrt (1 + w) * sqrt (sqrt (1 + w))) - 1 - rP4 x s| ≤
      |(1 + x) / (sqrt (1 + w) * sqrt (sqrt (1 + w))) - (1 + x) * hP4 w| +
      |(1 + x) * hP4 w - 1 - rP4 x s| := by
    have h := abs_add_le ((1 + x) / (sqrt (1 + w) * sqrt (sqrt (1 + w))) - (1 + x) * hP4 w)
      ((1 + x) * hP4 w - 1 - rP4 x s)
    rwa [show (1 + x) / (sqrt (1 + w) * sqrt (sqrt (1 + w))) -
        (1 + x) * hP4 w + ((1 + x) * hP4 w - 1 - rP4 x s) =
      (1 + x) / (sqrt (1 + w) * sqrt (sqrt (1 + w))) - 1 - rP4 x s
      by ring] at h
  linarith
private noncomputable def kr1 (e z : Vec3) : Vec3 := (-3 * inner ℝ z e) • e + z
private noncomputable def kr2 (e z : Vec3) : Vec3 :=
  (15 / 2 * (inner ℝ z e) ^ 2 - 3 / 2 * ‖z‖ ^ 2) • e + (-3 * inner ℝ z e) • z
private noncomputable def kr3 (e z : Vec3) : Vec3 :=
  (-35 / 2 * (inner ℝ z e) ^ 3 + 15 / 2 * inner ℝ z e * ‖z‖ ^ 2) • e +
    (15 / 2 * (inner ℝ z e) ^ 2 - 3 / 2 * ‖z‖ ^ 2) • z
private noncomputable def kr4 (e z : Vec3) : Vec3 := (315 / 8 * (inner ℝ z e) ^ 4 -
      105 / 4 * (inner ℝ z e) ^ 2 * ‖z‖ ^ 2 + 15 / 8 * ‖z‖ ^ 4) • e +
    (-35 / 2 * (inner ℝ z e) ^ 3 + 15 / 2 * inner ℝ z e * ‖z‖ ^ 2) • z
private lemma kHmg (e z : Vec3) (s : ℝ) : kr1 e (s • z) = s • kr1 e z ∧
    kr2 e (s • z) = (s ^ 2) • kr2 e z ∧
    kr3 e (s • z) = (s ^ 3) • kr3 e z ∧
    kr4 e (s • z) = (s ^ 4) • kr4 e z := by
  have hn : ‖s • z‖ ^ 2 = s ^ 2 * ‖z‖ ^ 2 := by rw [norm_smul, norm_eq_abs, mul_pow, sq_abs]
  have hn4 : ‖s • z‖ ^ 4 = s ^ 4 * ‖z‖ ^ 4 := by
    calc ‖s • z‖ ^ 4 = (‖s • z‖ ^ 2) ^ 2 := by ring
      _ = s ^ 4 * ‖z‖ ^ 4 := by rw [hn]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [kr1, isl, smul_add, smul_smul]
    exact congr_arg₂ (· + ·) (congr_arg (· • e) (by ring)) rfl
  · simp only [kr2, isl, hn, smul_add, smul_smul]
    exact congr_arg₂ (· + ·) (congr_arg (· • e) (by ring)) (congr_arg (· • z) (by ring))
  · simp only [kr3, isl, hn, smul_add, smul_smul]
    exact congr_arg₂ (· + ·) (congr_arg (· • e) (by ring)) (congr_arg (· • z) (by ring))
  · simp only [kr4, isl, hn, hn4, smul_add, smul_smul]
    exact congr_arg₂ (· + ·) (congr_arg (· • e) (by ring)) (congr_arg (· • z) (by ring))
private lemma kern_nbd {e : Vec3} (he : ‖e‖ = 1) (z : Vec3) :
    ‖kr1 e z‖ ≤ 4 * ‖z‖ ∧ ‖kr2 e z‖ ≤ 12 * ‖z‖ ^ 2 ∧
    ‖kr3 e z‖ ≤ 34 * ‖z‖ ^ 3 ∧ ‖kr4 e z‖ ≤ 93 * ‖z‖ ^ 4 := by
  let t : ℝ := inner ℝ z e; have hzn : 0 ≤ ‖z‖ := norm_nonneg z
  have ht : |t| ≤ ‖z‖ := by simpa [t, he] using ain z e
  have ht2 : t ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs t]; exact pl0 (ann t) ht 2
  have ht3 : |t| ^ 3 ≤ ‖z‖ ^ 3 := pl0 (ann t) ht 3
  have ht4 : t ^ 4 ≤ ‖z‖ ^ 4 := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ ≤ (‖z‖ ^ 2) ^ 2 := pl0 (s0n t) ht2 2
      _ = ‖z‖ ^ 4 := by ring
  have hsm (a b : ℝ) : ‖a • e + b • z‖ ≤ |a| + |b| * ‖z‖ :=
    (norm_add_le _ _).trans (by simp only [norm_smul, norm_eq_abs, he, mul_one]; exact le_rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := hsm (-3 * t) 1
    simp only [one_smul, abs_one, one_mul, abs_mul, abs_of_neg (by norm_num : (-3 : ℝ) < 0)] at h0
    exact h0.trans (by linarith)
  · refine (hsm _ _).trans ?_
    have h1 : |15 / 2 * t ^ 2 - 3 / 2 * ‖z‖ ^ 2| ≤ 9 * ‖z‖ ^ 2 := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith)
    have h2 : |-3 * t| * ‖z‖ ≤ 3 * ‖z‖ ^ 2 := by
      rw [abs_mul, abs_of_neg (by norm_num : (-3 : ℝ) < 0), sq, ← mul_assoc]
      exact mlr (by linarith) hzn
    linarith
  · refine (hsm _ _).trans ?_
    have h1 : |-35 / 2 * t ^ 3 + 15 / 2 * t * ‖z‖ ^ 2| ≤ 25 * ‖z‖ ^ 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_of_neg (by norm_num : (-35 / 2 : ℝ) < 0),
        abs_of_nonneg (q0 15 2), abs_of_nonneg (s0n ‖z‖)]
      linarith [ht3, mlr ht (s0n ‖z‖)]
    have h2 : |15 / 2 * t ^ 2 - 3 / 2 * ‖z‖ ^ 2| ≤ 9 * ‖z‖ ^ 2 := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith)
    linarith [mlr h2 hzn]
  · refine (hsm _ _).trans ?_
    have h1 : |315 / 8 * t ^ 4 - 105 / 4 * t ^ 2 * ‖z‖ ^ 2 + 15 / 8 * ‖z‖ ^ 4| ≤ 68 * ‖z‖ ^ 4 := by
      refine (abs_add_le _ _).trans ?_
      have h1a : |315 / 8 * t ^ 4 - 105 / 4 * t ^ 2 * ‖z‖ ^ 2| ≤ (525 / 8 : ℝ) * ‖z‖ ^ 4 :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          linarith [ht4, mlr ht2 (s0n ‖z‖)])
      rw [abs_of_nonneg (mnn (q0 15 8) (pnn (norm_nonneg z) 4))]
      linarith [pnn hzn 4]
    have h2 : |-35 / 2 * t ^ 3 + 15 / 2 * t * ‖z‖ ^ 2| ≤ 25 * ‖z‖ ^ 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_of_neg (by norm_num : (-35 / 2 : ℝ) < 0),
        abs_of_nonneg (q0 15 2), abs_of_nonneg (s0n ‖z‖)]
      linarith [ht3, mlr ht (s0n ‖z‖)]
    linarith [mlr h2 hzn]
private lemma nKern_ap4 {e z : Vec3} (he : ‖e‖ = 1) (hz : ‖z‖ ≤ 1 / 8) :
    ‖(1 / ‖e + z‖ ^ 3) • (e + z) - e -
        (kr1 e z + kr2 e z + kr3 e z + kr4 e z)‖ ≤ 40000 * ‖z‖ ^ 5 := by
  let t : ℝ := inner ℝ z e; let r : ℝ := ‖z‖ ^ 2; let w : ℝ := 2 * t + r
  have hzn : 0 ≤ ‖z‖ := norm_nonneg z
  have ht : |t| ≤ ‖z‖ := by simpa [t, he] using ain z e
  have hbO : |w| ≤ 3 * ‖z‖ := (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_pos (zero_lt_two' ℝ), abs_of_nonneg (s0n ‖z‖), sq]
    linarith [mlr (hz.trans (by norm_num : (1 / 8 : ℝ) ≤ 1)) hzn])
  have hal : |w| ≤ 1 / 2 := by linarith
  have hnsq : ‖e + z‖ ^ 2 = 1 + w := by
    rw [norm_add_sq_real, he, icV z e]; simp only [w, t, r]; ring
  have hcube : ‖e + z‖ ^ 3 = (1 + w) * sqrt (1 + w) := by
    have hn : ‖e + z‖ = sqrt (1 + w) := by rw [← sqrt_sq (norm_nonneg _), hnsq]
    calc ‖e + z‖ ^ 3 = ‖e + z‖ ^ 2 * ‖e + z‖ := by ring
      _ = (1 + w) * sqrt (1 + w) := by rw [hnsq, hn]
  rw [hcube]; have h1 := inv32_q4 hal
  have hpart1 : ‖(1 / ((1 + w) * sqrt (1 + w))) • (e + z) - qP4 w • (e + z)‖ ≤ 37000 * ‖z‖ ^ 5 := by
    rw [← sub_smul, norm_smul, norm_eq_abs]
    have hez : ‖e + z‖ ≤ 9 / 8 := (norm_add_le e z).trans (by rw [he]; linarith)
    have hw5 : |w| ^ 5 ≤ 243 * ‖z‖ ^ 5 :=
      (pl0 (ann w) hbO 5).trans_eq (by ring)
    calc |1 / ((1 + w) * sqrt (1 + w)) - qP4 w| * ‖e + z‖
        ≤ (133 * (243 * ‖z‖ ^ 5)) * (9 / 8 : ℝ) :=
          mul_le_mul (h1.trans (by linarith)) hez (norm_nonneg _) (by positivity)
      _ ≤ 37000 * ‖z‖ ^ 5 := by linarith [pnn hzn 5]
  have hm (p q k : ℕ) (hk : k ≤ p + 2 * q) : |t ^ p * r ^ q| ≤ ‖z‖ ^ k := by
    rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (s0n ‖z‖)]
    calc |t| ^ p * (‖z‖ ^ 2) ^ q ≤ ‖z‖ ^ p * (‖z‖ ^ 2) ^ q :=
          mlr (pl0 (ann t) ht p) (by positivity)
      _ = ‖z‖ ^ k * ‖z‖ ^ (p + 2 * q - k) := by
          rw [← pow_mul, ← pow_add, ← pow_add, Nat.add_sub_of_le hk]
      _ ≤ ‖z‖ ^ k * 1 := mll
          (pow_le_one₀ hzn (by linarith)) (pnn hzn k)
      _ = ‖z‖ ^ k := mul_one _
  let ce : ℝ := t ^ 3 * r * (315 / 4) - t * r ^ 2 * (105 / 8) + t ^ 2 * r ^ 2 * (945 / 16) -
    r ^ 3 * (35 / 16) + t * r ^ 3 * (315 / 16) + r ^ 4 * (315 / 128)
  let cz : ℝ := t ^ 4 * (315 / 8) - t ^ 2 * r * (105 / 4) + r ^ 2 * (15 / 8) + ce
  have hdec : qP4 w • (e + z) - e - (kr1 e z + kr2 e z + kr3 e z + kr4 e z) = ce • e + cz • z := by
    dsimp only [qP4, w, t, r, kr1, kr2, kr3, kr4, ce, cz]
    simp_rw [smul_add, add_smul, sub_smul]
    ext i; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have hce : |ce| ≤ 200 * ‖z‖ ^ 5 := by
    have m1 : |t ^ 3 * r| ≤ ‖z‖ ^ 5 := by simpa using hm 3 1 5 (bL rfl)
    have m2 : |t * r ^ 2| ≤ ‖z‖ ^ 5 := by simpa using hm 1 2 5 (bL rfl)
    have m3 := hm 2 2 5 (bL rfl)
    have m4 : |r ^ 3| ≤ ‖z‖ ^ 5 := by simpa using hm 0 3 5 (bL rfl)
    have m5 : |t * r ^ 3| ≤ ‖z‖ ^ 5 := by simpa using hm 1 3 5 (bL rfl)
    have m6 : |r ^ 4| ≤ ‖z‖ ^ 5 := by simpa using hm 0 4 5 (bL rfl)
    have sc {a c : ℝ} (hc : 0 ≤ c) (ha : |a| ≤ ‖z‖ ^ 5) : |a * c| ≤ c * ‖z‖ ^ 5 := by
      rw [abs_mul, abs_of_nonneg hc, mul_comm]; exact mll ha hc
    dsimp only [ce]
    have ab {X Y CX CY : ℝ} (hX : |X| ≤ CX) (hY : |Y| ≤ CY) : |X + Y| ≤ CX + CY :=
      (abs_add_le X Y).trans (add_le_add hX hY)
    have sb {X Y CX CY : ℝ} (hX : |X| ≤ CX) (hY : |Y| ≤ CY) : |X - Y| ≤ CX + CY :=
      (abs_sub X Y).trans (add_le_add hX hY)
    have s1 := sc (q0 315 4) m1
    have s2 := sc (q0 105 8) m2
    have s3 := sc (q0 945 16) m3
    have s4 := sc (q0 35 16) m4
    have s5 := sc (q0 315 16) m5
    have s6 := sc (q0 315 128) m6
    exact (ab (ab (sb (ab (sb s1 s2) s3) s4) s5) s6).trans (by linarith [pnn hzn 5])
  have hcz : |cz| ≤ 300 * ‖z‖ ^ 4 := by
    have m1 : |t ^ 4| ≤ ‖z‖ ^ 4 := by simpa using hm 4 0 4 (bL rfl)
    have m2 : |t ^ 2 * r| ≤ ‖z‖ ^ 4 := by simpa using hm 2 1 4 (bL rfl)
    have m3 : |r ^ 2| ≤ ‖z‖ ^ 4 := by simpa using hm 0 2 4 (bL rfl)
    have hce4 : |ce| ≤ 200 * ‖z‖ ^ 4 := hce.trans (by
      have : ‖z‖ ^ 5 ≤ ‖z‖ ^ 4 := by
        calc ‖z‖ ^ 5 = ‖z‖ ^ 4 * ‖z‖ := by ring
          _ ≤ ‖z‖ ^ 4 * 1 := mll (by linarith) (pnn hzn 4)
          _ = ‖z‖ ^ 4 := mul_one _
      linarith)
    have sc {a c : ℝ} (hc : 0 ≤ c) (ha : |a| ≤ ‖z‖ ^ 4) : |a * c| ≤ c * ‖z‖ ^ 4 := by
      rw [abs_mul, abs_of_nonneg hc, mul_comm]; exact mll ha hc
    dsimp only [cz]
    have s1 := sc (q0 315 8) m1
    have s2 := sc (q0 105 4) m2
    have s3 := sc (q0 15 8) m3
    have ab {X Y CX CY : ℝ} (hX : |X| ≤ CX) (hY : |Y| ≤ CY) : |X + Y| ≤ CX + CY :=
      (abs_add_le X Y).trans (add_le_add hX hY)
    have sb {X Y CX CY : ℝ} (hX : |X| ≤ CX) (hY : |Y| ≤ CY) : |X - Y| ≤ CX + CY :=
      (abs_sub X Y).trans (add_le_add hX hY)
    exact (ab (ab (sb s1 s2) s3) hce4).trans (by linarith [pnn hzn 4])
  have hpart2 : ‖qP4 w • (e + z) - e -
      (kr1 e z + kr2 e z + kr3 e z + kr4 e z)‖ ≤ 500 * ‖z‖ ^ 5 := by
    rw [hdec]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, he, mul_one]
    have hcz' : |cz| * ‖z‖ ≤ 300 * ‖z‖ ^ 5 :=
      (mlr hcz hzn).trans_eq (by ring)
    linarith
  have hsplit : (1 / ((1 + w) * sqrt (1 + w))) • (e + z) - e -
      (kr1 e z + kr2 e z + kr3 e z + kr4 e z) =
      ((1 / ((1 + w) * sqrt (1 + w))) • (e + z) - qP4 w • (e + z)) +
      (qP4 w • (e + z) - e - (kr1 e z + kr2 e z + kr3 e z + kr4 e z)) := by abel
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith [pnn hzn 5])
private noncomputable def bMl (kern : Vec3 → Vec3 → Vec3)
    (rho : Vec3 → ℝ) (c e : Vec3) (g : SO3) : Vec3 :=
  (totalMass rho)⁻¹ • ∫ y : Vec3, rho y • kern e (rotVec g (y - c))
private lemma bMult_bd {kern : Vec3 → Vec3 → Vec3} {e : Vec3}
    {C : ℝ} {m : ℕ} (hC : 0 ≤ C) (hcont : Continuous (kern e))
    (hbnd : ∀ z : Vec3, ‖kern e z‖ ≤ C * ‖z‖ ^ m)
    {rho : Vec3 → ℝ} {c : Vec3} {R : ℝ}
    (hint : Integrable rho) (hnn : ∀ x, 0 ≤ rho x)
    (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0) (hm : 0 < totalMass rho) (_hR : 0 ≤ R) :
    (∀ g : SO3, Integrable (fun y : Vec3 => rho y • kern e (rotVec g (y - c)))) ∧
    Continuous (bMl kern rho c e) ∧
    (∀ g : SO3, ‖bMl kern rho c e g‖ ≤ C * R ^ m) := by
  let B : ℝ := C * R ^ m
  have hpt : ∀ (g : SO3) (y : Vec3), ‖rho y • kern e (rotVec g (y - c))‖ ≤ B * ‖rho y‖ := by
    intro g y
    by_cases hy : ‖y - c‖ ≤ R
    · rw [norm_smul, mul_comm]; refine mlr ?_ (norm_nonneg (rho y))
      calc ‖kern e (rotVec g (y - c))‖ ≤ C * ‖rotVec g (y - c)‖ ^ m := hbnd _
        _ = C * ‖y - c‖ ^ m := by rw [rNm]
        _ ≤ C * R ^ m := mll (pl0 (norm_nonneg _) hy m) hC
    · simp [hsupp y (lt_of_not_ge hy)]
  have hcv : ∀ g : SO3, Integrable
      (fun y : Vec3 => rho y • kern e (rotVec g (y - c))) := fun g => by
    have hck : Continuous (fun y : Vec3 => kern e (rotVec g (y - c))) :=
      hcont.comp ((cont_rotR g).comp (continuous_id.sub continuous_const))
    exact (cmI hint.norm B).mono' (hint.aestronglyMeasurable.smul hck.aestronglyMeasurable)
      (of_forall (hpt g))
  have hdN : Continuous (bMl kern rho c e) := by
    refine Continuous.const_smul ?_ (totalMass rho)⁻¹
    exact MeasureTheory.continuous_of_dominated (bound := fun y : Vec3 => B * ‖rho y‖)
      (fun g => (hcv g).aestronglyMeasurable)
      (fun g => of_forall (hpt g))
      (cmI hint.norm B)
      (of_forall fun y => (hcont.comp (cRL (y - c))).const_smul (rho y))
  have hdz : ∀ g : SO3, ‖bMl kern rho c e g‖ ≤ B := fun g => by
    unfold bMl; rw [norm_smul, norm_eq_abs, abs_inv, abs_of_pos hm]
    have hcY : ‖∫ y : Vec3, rho y • kern e (rotVec g (y - c))‖ ≤ B * totalMass rho := by
      calc ‖∫ y : Vec3, rho y • kern e (rotVec g (y - c))‖
          ≤ ∫ y : Vec3, ‖rho y • kern e (rotVec g (y - c))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : Vec3, B * ‖rho y‖ := integral_mono (hcv g).norm (cmI hint.norm B) (hpt g)
        _ = B * ∫ y : Vec3, rho y := by
            rw [icm]
            exact congr_arg (B * ·) (congr_arg _ (funext fun y => Real.norm_of_nonneg (hnn y)))
        _ = B * totalMass rho := rfl
    calc (totalMass rho)⁻¹ * ‖∫ y : Vec3, rho y • kern e (rotVec g (y - c))‖
        ≤ (totalMass rho)⁻¹ * (B * totalMass rho) := mll hcY (inv_nonneg.mpr (hm.le))
      _ = B := by rw [mul_comm B, inv_mul_cancel_left₀ hm.ne']
  exact ⟨hcv, hdN, hdz⟩
private lemma con_ker (e : Vec3) : Continuous (kr1 e) ∧ Continuous (kr2 e) ∧
    Continuous (kr3 e) ∧ Continuous (kr4 e) := by
  have ht : Continuous (fun z : Vec3 => inner ℝ z e) := continuous_id.inner continuous_const
  have hr : Continuous (fun z : Vec3 => ‖z‖ ^ 2) := continuous_norm.pow 2
  have hr4 : Continuous (fun z : Vec3 => ‖z‖ ^ 4) := continuous_norm.pow 4
  have ht2 := ht.pow 2; have ht3 := ht.pow 3
  have cs {f : Vec3 → ℝ} (hf : Continuous f) (c : ℝ) : Continuous (fun z => c * f z) :=
    hf.const_mul c
  refine ⟨((cs ht _).smul continuous_const).add continuous_id,
    ((cSub (cs ht2 _) (cs hr _)).smul continuous_const).add ((cs ht _).smul continuous_id),
    ((cAdd (cs ht3 _) (cMul (cs ht _) hr)).smul continuous_const).add
      ((cSub (cs ht2 _) (cs hr _)).smul continuous_id),
    ((cAdd (cSub (cs (ht.pow 4) _) (cMul (cs ht2 _) hr)) (cs hr4 _)).smul continuous_const).add
      ((cAdd (cs ht3 _) (cMul (cs ht _) hr)).smul continuous_id)⟩
private lemma nF_mult {rho : Vec3 → ℝ} {c e : Vec3} {R D : ℝ}
    (hint : Integrable rho) (hnn : ∀ x, 0 ≤ rho x)
    (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0) (hm : 0 < totalMass rho)
    (hR : 0 ≤ R) (he : ‖e‖ = 1) (hD_pos : 0 < D) (hDR : 40 * R ≤ D) (g : SO3) :
    ‖nFc rho (c - D • e) c g - e - (D⁻¹ • bMl kr1 rho c e g + (D⁻¹ ^ 2) • bMl kr2 rho c e g +
          (D⁻¹ ^ 3) • bMl kr3 rho c e g + (D⁻¹ ^ 4) • bMl kr4 rho c e g)‖ ≤
      40000 * (R / D) ^ 5 ∧
    ‖nFc rho (c - D • e) c g - e‖ ≤ 5 * (R / D) := by
  let r0 : Vec3 := c - D • e
  have hsub : c - r0 = D • e := by simp [r0]
  have hgo : ‖c - r0‖ = D := by rw [hsub, norm_smul, norm_eq_abs, abs_of_pos hD_pos, he, mul_one]
  have hdist : R < ‖c - r0‖ := by rw [hgo]; linarith
  obtain ⟨hc1, hc2, hc3, hc4⟩ := con_ker e; have hb := kern_nbd he
  obtain ⟨hi1, _, hn1⟩ := bMult_bd (e := e) (C := 4) (m := 1) (n0 4)
    hc1 (fun z => by simpa only [pow_one] using (hb z).1) hint hnn hsupp hm hR
  obtain ⟨hi2, _, hn2⟩ := bMult_bd (e := e) (C := 12) (m := 2) (n0 12)
    hc2 (fun z => (hb z).2.1) hint hnn hsupp hm hR
  obtain ⟨hi3, _, hn3⟩ := bMult_bd (e := e) (C := 34) (m := 3) (n0 34)
    hc3 (fun z => (hb z).2.2.1) hint hnn hsupp hm hR
  obtain ⟨hi4, _, hn4⟩ := bMult_bd (e := e) (C := 93) (m := 4) (n0 93)
    hc4 (fun z => (hb z).2.2.2) hint hnn hsupp hm hR
  let fk (y : Vec3) : Vec3 := (1 / ‖e + D⁻¹ • rotVec g (y - c)‖ ^ 3) • (e + D⁻¹ • rotVec g (y - c))
  have hbZ : nFc rho r0 c g = (totalMass rho)⁻¹ • ∫ y : Vec3, rho y • fk y := by
    rw [nor_eq, hgo]; refine congr_arg _ (congr_arg _ (funext fun y => congr_arg (rho y • ·) ?_))
    have hv : c + rotVec g (y - c) - r0 = D • (e + D⁻¹ • rotVec g (y - c)) := by
      rw [show c + rotVec g (y - c) - r0 = (c - r0) + rotVec g (y - c) by abel, hsub,
        smul_add, smul_smul, mc0 (hD_pos.ne'), one_smul]
    rw [hv, norm_smul, norm_eq_abs, abs_of_pos hD_pos, mul_pow, smul_smul]
    exact congr_arg (· • (e + D⁻¹ • rotVec g (y - c))) (by
      simp only [div_eq_mul_inv, mul_inv, one_mul]
      trans (D ^ 3 * (D ^ 3)⁻¹) * (‖e + D⁻¹ • rotVec g (y - c)‖ ^ 3)⁻¹
      · ring
      · rw [mc0 (pnz 3 hD_pos.ne'), one_mul])
  have hbo : Integrable (fun y : Vec3 => rho y • fk y) := by
    have hbf := (iBF hint hsupp 1 1 hR hdist g).smul (-D ^ 2)
    refine hbf.congr (of_forall fun y => ?_)
    have hv : c + rotVec g (y - c) - r0 = D • (e + D⁻¹ • rotVec g (y - c)) := by
      rw [show c + rotVec g (y - c) - r0 = (c - r0) + rotVec g (y - c) by abel, hsub,
        smul_add, smul_smul, mc0 (hD_pos.ne'), one_smul]
    dsimp only [Pi.smul_apply, fk, newtonField]
    rw [hv, one_mul, norm_smul, norm_eq_abs, abs_of_pos hD_pos, mul_pow,
      smul_smul, smul_smul, smul_smul, smul_smul]
    refine congr_arg (fun s : ℝ => s • (e + D⁻¹ • rotVec g (y - c))) ?_
    simp only [div_eq_mul_inv, mul_inv, one_mul, neg_mul, mul_neg, neg_neg]
    trans (D ^ 3 * (D ^ 3)⁻¹) * (rho y * (‖e + D⁻¹ • rotVec g (y - c)‖ ^ 3)⁻¹)
    · ring
    · rw [mc0 (pnz 3 hD_pos.ne'), one_mul]
  have hho : e = (totalMass rho)⁻¹ • ∫ y : Vec3, rho y • e := by
    rw [iscV, ← totalMass, smul_smul, ic0 (hm.ne'), one_smul]
  let rem (y : Vec3) : Vec3 :=
    fk y - e - (kr1 e (D⁻¹ • rotVec g (y - c)) + kr2 e (D⁻¹ • rotVec g (y - c)) +
      kr3 e (D⁻¹ • rotVec g (y - c)) + kr4 e (D⁻¹ • rotVec g (y - c)))
  have hde : (fun y : Vec3 => rho y • rem y) = fun y : Vec3 => rho y • fk y - rho y • e -
        (D⁻¹ • (rho y • kr1 e (rotVec g (y - c))) + (D⁻¹ ^ 2) • (rho y • kr2 e (rotVec g (y - c))) +
          (D⁻¹ ^ 3) • (rho y • kr3 e (rotVec g (y - c))) +
          (D⁻¹ ^ 4) • (rho y • kr4 e (rotVec g (y - c)))) := by
    funext y; obtain ⟨hk1, hk2, hk3, hk4⟩ := kHmg e (rotVec g (y - c)) D⁻¹
    simp only [rem, hk1, hk2, hk3, hk4, smul_sub, smul_add, smul_comm (rho y)]
  have ji1 : Integrable
      (fun y : Vec3 => D⁻¹ • (rho y • kr1 e (rotVec g (y - c)))) := (hi1 g).smul D⁻¹
  have ji2 : Integrable (fun y : Vec3 => (D⁻¹ ^ 2) • (rho y • kr2 e (rotVec g (y - c)))) :=
    (hi2 g).smul (D⁻¹ ^ 2)
  have ji3 : Integrable (fun y : Vec3 => (D⁻¹ ^ 3) • (rho y • kr3 e (rotVec g (y - c)))) :=
    (hi3 g).smul (D⁻¹ ^ 3)
  have ji4 : Integrable (fun y : Vec3 => (D⁻¹ ^ 4) • (rho y • kr4 e (rotVec g (y - c)))) :=
    (hi4 g).smul (D⁻¹ ^ 4)
  have hdI : Integrable (fun y : Vec3 => rho y • rem y) := by
    rw [hde]; exact subIV (subIV hbo (smcV hint e)) (addIV (addIV (addIV ji1 ji2) ji3) ji4)
  have hcomb : nFc rho r0 c g - e - (D⁻¹ • bMl kr1 rho c e g + (D⁻¹ ^ 2) • bMl kr2 rho c e g +
        (D⁻¹ ^ 3) • bMl kr3 rho c e g + (D⁻¹ ^ 4) • bMl kr4 rho c e g) =
      (totalMass rho)⁻¹ • ∫ y : Vec3, rho y • rem y := by
    rw [hde, isubV (subIV hbo (smcV hint e)) (addIV (addIV (addIV ji1 ji2) ji3) ji4),
      isubV hbo (smcV hint e),
      iaddV (addIV (addIV ji1 ji2) ji3) ji4, iaddV (addIV ji1 ji2) ji3, iaddV ji1 ji2,
      isV, isV, isV, isV]
    simp only [smul_sub, smul_add, ← hbZ, ← hho, bMl, smul_comm (totalMass rho)⁻¹]
  have hft : ∀ y : Vec3, ‖rho y • rem y‖ ≤ (40000 * (R / D) ^ 5) * rho y := fun y => by
    by_cases hy : ‖y - c‖ ≤ R
    · rw [norm_smul, Real.norm_of_nonneg (hnn y), mul_comm]; refine mlr ?_ (hnn y)
      have hfA : ‖D⁻¹ • rotVec g (y - c)‖ ≤ R / D := by
        rw [norm_smul, norm_eq_abs, abs_inv, abs_of_pos hD_pos, rNm, div_eq_inv_mul]
        exact mll hy (inv_nonneg.mpr (hD_pos.le))
      have hz8 : ‖D⁻¹ • rotVec g (y - c)‖ ≤ 1 / 8 :=
        hfA.trans (by rw [div_le_iff₀ hD_pos]; linarith)
      exact (nKern_ap4 he hz8).trans
        (mll (pl0 (norm_nonneg _) hfA 5) (by norm_num))
    · simp [hsupp y (lt_of_not_ge hy)]
  have hmain : ‖nFc rho r0 c g - e - (D⁻¹ • bMl kr1 rho c e g + (D⁻¹ ^ 2) • bMl kr2 rho c e g +
        (D⁻¹ ^ 3) • bMl kr3 rho c e g + (D⁻¹ ^ 4) • bMl kr4 rho c e g)‖ ≤
      40000 * (R / D) ^ 5 := by
    rw [hcomb, norm_smul, norm_eq_abs, abs_inv, abs_of_pos hm]
    have hI : ‖∫ y : Vec3, rho y • rem y‖ ≤ 40000 * (R / D) ^ 5 * totalMass rho :=
      (norm_integral_le_integral_norm _).trans ((integral_mono hdI.norm (cmI hint _) hft).trans_eq
          (icm _ rho))
    calc (totalMass rho)⁻¹ * ‖∫ y : Vec3, rho y • rem y‖
        ≤ (totalMass rho)⁻¹ * (40000 * (R / D) ^ 5 * totalMass rho) :=
          mll hI (inv_nonneg.mpr (hm.le))
      _ = 40000 * (R / D) ^ 5 := by rw [mul_comm _ (totalMass rho), inv_mul_cancel_left₀ hm.ne']
  refine ⟨hmain, ?_⟩
  let u : ℝ := R / D; have hgK : 0 ≤ u := div_nonneg hR (hD_pos.le)
  have hu40 : u ≤ 1 / 40 := by dsimp only [u]; rw [div_le_iff₀ hD_pos]; linarith
  have hk (m : ℕ) (C : ℝ) (v : Vec3) (hv : ‖v‖ ≤ C * R ^ m) : ‖(D⁻¹ ^ m) • v‖ ≤ C * u ^ m := by
    rw [norm_smul, norm_eq_abs, abs_pow, abs_inv, abs_of_pos hD_pos]
    calc D⁻¹ ^ m * ‖v‖ ≤ D⁻¹ ^ m * (C * R ^ m) := mll hv (by positivity)
      _ = C * u ^ m := by simp only [u, div_eq_mul_inv, mul_pow]; ring
  have b1 := hk 1 4 _ (hn1 g); simp only [pow_one] at b1
  have b2 := hk 2 12 _ (hn2 g); have b3 := hk 3 34 _ (hn3 g); have b4 := hk 4 93 _ (hn4 g)
  have hgZ := (nm4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add b1 b2) b3) b4)
  have htri := norm_add_le (nFc rho r0 c g - e -
      (D⁻¹ • bMl kr1 rho c e g + (D⁻¹ ^ 2) • bMl kr2 rho c e g +
        (D⁻¹ ^ 3) • bMl kr3 rho c e g + (D⁻¹ ^ 4) • bMl kr4 rho c e g))
    (D⁻¹ • bMl kr1 rho c e g + (D⁻¹ ^ 2) • bMl kr2 rho c e g +
      (D⁻¹ ^ 3) • bMl kr3 rho c e g + (D⁻¹ ^ 4) • bMl kr4 rho c e g)
  rw [sub_add_cancel] at htri
  have hup (k : ℕ) : u ^ (k + 1) ≤ (1 / 40 : ℝ) ^ k * u := by
    rw [pow_succ]; exact mlr (pl0 hgK hu40 k) hgK
  have hu2 : u ^ 2 ≤ (1 / 40 : ℝ) * u := (hup 1).trans_eq (by ring)
  have hu3 : u ^ 3 ≤ (1 / 1600 : ℝ) * u := (hup 2).trans_eq (by ring)
  have hu4 : u ^ 4 ≤ (1 / 64000 : ℝ) * u := (hup 3).trans_eq (by ring)
  have hu5 : u ^ 5 ≤ (1 / 2560000 : ℝ) * u := (hup 4).trans_eq (by ring)
  linarith
private lemma rp4_sub (x y s t : ℝ) : rP4 x s - rP4 y t =
    (x - y) * (-(1 / 2 : ℝ) + 3 / 8 * (x + y) - 5 / 16 * (x ^ 2 + x * y + y ^ 2) + 15 / 8 * s +
      35 / 128 * ((x + y) * (x ^ 2 + y ^ 2)) - 105 / 32 * ((x + y) * s)) +
    (s - t) * (-(3 / 4 : ℝ) + 15 / 8 * y - 105 / 32 * y ^ 2 + 21 / 32 * (s + t)) := by
  dsimp only [rP4]; ring
private lemma resp_tr {u : ℝ} (hu : 0 ≤ u) (hRt : u ≤ 1 / 40) {p1 p2 p3 p4 q2 q3 q4 : ℝ}
    (hp1 : |p1| ≤ 4 * u) (hp2 : |p2| ≤ 12 * u ^ 2) (hp3 : |p3| ≤ 34 * u ^ 3)
    (hp4 : |p4| ≤ 93 * u ^ 4) (hq2 : |q2| ≤ 16 * u ^ 2) (hq3 : |q3| ≤ 96 * u ^ 3)
    (hq4 : |q4| ≤ 416 * u ^ 4) (hs0_le : |q2 + q3 + q4| ≤ 25 * u ^ 2) :
    let x0 := p1 + p2 + p3 + p4; let s0 := q2 + q3 + q4; let g1 := -(1 / 2 : ℝ) * p1
    let g2 := -(1 / 2 : ℝ) * p2 + 3 / 8 * p1 ^ 2 - 3 / 4 * q2
    let g3 := -(1 / 2 : ℝ) * p3 + 3 / 4 * p1 * p2 - 3 / 4 * q3 - 5 / 16 * p1 ^ 3 + 15 / 8 * p1 * q2
    let g4 := -(1 / 2 : ℝ) * p4 + 3 / 8 * p2 ^ 2 + 3 / 4 * p1 * p3 - 3 / 4 * q4 -
      15 / 16 * p1 ^ 2 * p2 + 15 / 8 * p2 * q2 + 15 / 8 * p1 * q3 +
      35 / 128 * p1 ^ 4 - 105 / 32 * p1 ^ 2 * q2 + 21 / 32 * q2 ^ 2
    |rP4 x0 s0 - (g1 + g2 + g3 + g4)| ≤ 10000000 * u ^ 5 := by
  intro x0 s0 g1 g2 g3 g4
  rcases eq_or_lt_of_le hu with rfl | hup
  · have z0 {a C : ℝ} {m : ℕ} (hm : m ≠ 0) (h : |a| ≤ C * (0 : ℝ) ^ m) : a = 0 :=
      abs_nonpos_iff.mp (by simpa only [zero_pow hm, mul_zero] using h)
    dsimp only [rP4, x0, s0, g1, g2, g3, g4]
    have z1 : p1 = 0 := z0 one_ne_zero (by simpa only [pow_one] using hp1)
    rw [z1, z0 two_ne_zero hp2, z0 (Nat.succ_ne_zero _) hp3, z0 (Nat.succ_ne_zero _) hp4,
      z0 two_ne_zero hq2, z0 (Nat.succ_ne_zero _) hq3, z0 (Nat.succ_ne_zero _) hq4]; norm_num
  have hpm {A B CA CB : ℝ} {m n : ℕ} (hA : |A| ≤ CA * u ^ m) (hB : |B| ≤ CB * u ^ n)
      (hmn : Nat.ble 5 (m + n) = true := by rfl) : |A * B| ≤ CA * CB * u ^ 5 := by
    have hCA : 0 ≤ CA := nonneg_of_mul_nonneg_left ((ann A).trans hA) (pow_pos hup m)
    have hCB : 0 ≤ CB := nonneg_of_mul_nonneg_left ((ann B).trans hB) (pow_pos hup n)
    rw [abs_mul]
    calc |A| * |B| ≤ (CA * u ^ m) * (CB * u ^ n) :=
          mul_le_mul hA hB (ann _) ((ann A).trans hA)
      _ = CA * CB * (u ^ 5 * u ^ (m + n - 5)) := by
          rw [show (CA * u ^ m) * (CB * u ^ n) = CA * CB * (u ^ m * u ^ n) by ring,
            ← pow_add, ← pow_add, Nat.add_sub_of_le (Nat.le_of_ble_eq_true hmn)]
      _ ≤ CA * CB * (u ^ 5 * 1) := mll
          (mll (pow_le_one₀ hu (by linarith)) (pnn hu 5))
          (mnn hCA hCB)
      _ = CA * CB * u ^ 5 := by rw [mul_one]
  have hgU : u ^ 3 ≤ (1 / 40 : ℝ) * u ^ 2 := by rw [pow_succ']; exact mlr hRt (s0n u)
  have hgD : u ^ 4 ≤ (1 / 40 : ℝ) * u ^ 3 := by rw [pow_succ']; exact mlr hRt (pnn hu 3)
  have hhj : u ^ 4 ≤ (1 / 1600 : ℝ) * u ^ 2 := by linarith
  let pH := p2 + p3 + p4; let qH := q3 + q4
  have hu2p : 0 ≤ u ^ 2 := s0n u; have hu3p : 0 ≤ u ^ 3 := pnn hu 3
  have hpH : |pH| ≤ 15 * u ^ 2 := ((abs_add_le (p2 + p3) p4).trans
    (add_le_add (abs_add_le p2 p3) le_rfl)).trans (by linarith [hp2, hp3, hp4, hgU, hhj, hu2p])
  have hqH : |qH| ≤ 110 * u ^ 3 := (abs_add_le q3 q4).trans (by linarith [hq3, hq4, hgD, hu3p])
  have hp34 : |p3 + p4| ≤ 40 * u ^ 3 :=
    (abs_add_le p3 p4).trans (by linarith [hp3, hp4, hgD, hu3p])
  have hp12 : |p1 ^ 2| ≤ 16 * u ^ 2 := by
    rw [abs_pow]; exact (pl0 (ann _) hp1 2).trans_eq (by ring)
  have hp13 : |p1 ^ 3| ≤ 64 * u ^ 3 := by
    rw [abs_pow]; exact (pl0 (ann _) hp1 3).trans_eq (by ring)
  have hpH2 : |pH ^ 2| ≤ 225 * u ^ 4 := by
    rw [abs_pow]; exact (pl0 (ann _) hpH 2).trans_eq (by ring)
  have hpH3 : |pH ^ 3| ≤ 3375 * u ^ 6 := by
    rw [abs_pow]; exact (pl0 (ann _) hpH 3).trans_eq (by ring)
  have hp1H : |p1 * pH| ≤ 60 * u ^ 3 := by
    rw [abs_mul]; exact (mul_le_mul hp1 hpH (ann _) (by positivity)).trans_eq (by ring)
  let p34 := p3 + p4; change |p34| ≤ 40 * u ^ 3 at hp34
  have hid : rP4 x0 s0 - (g1 + g2 + g3 + g4) =
      3 / 4 * (p1 * p4) + 3 / 4 * (p2 * p34) + 3 / 8 * (p34 * p34) - 15 / 16 * (p1 ^ 2 * p34) +
      15 / 8 * (p1 * q4) + 15 / 8 * (p2 * qH) + 15 / 8 * (p34 * s0) - 15 / 16 * (p1 * pH ^ 2) -
      5 / 16 * (pH * pH ^ 2) + 35 / 32 * (p1 ^ 3 * pH) + 105 / 64 * (p1 ^ 2 * pH ^ 2) +
      35 / 32 * (p1 * pH ^ 3) + 35 / 128 * (pH ^ 2 * pH ^ 2) - 105 / 32 * (p1 ^ 2 * qH) -
      105 / 16 * ((p1 * pH) * s0) - 105 / 32 * (pH ^ 2 * s0) + 21 / 16 * (q2 * qH) +
      21 / 32 * (qH * qH) := by
    let L (a h r k : ℝ) : ℝ := -(1 / 2 : ℝ) * a - 1 / 2 * h + 3 / 8 * a ^ 2 + 3 / 4 * (a * h) +
      3 / 8 * h ^ 2 - 3 / 4 * r - 3 / 4 * k - 5 / 16 * a ^ 3 - 15 / 16 * (a ^ 2 * h) +
      15 / 8 * (a * r) + 15 / 8 * (a * k) + 15 / 8 * (h * (r + k)) + 35 / 128 * a ^ 4 -
      105 / 32 * (a ^ 2 * r) + 21 / 32 * r ^ 2
    have h4 (a h r k : ℝ) : rP4 (a + h) (r + k) - L a h r k =
        -(15 / 16 : ℝ) * (a * h ^ 2) - 5 / 16 * (h * h ^ 2) + 35 / 32 * (a ^ 3 * h) +
        105 / 64 * (a ^ 2 * h ^ 2) + 35 / 32 * (a * h ^ 3) + 35 / 128 * (h ^ 2 * h ^ 2) -
        105 / 32 * (a ^ 2 * k) - 105 / 16 * ((a * h) * (r + k)) -
        105 / 32 * (h ^ 2 * (r + k)) + 21 / 16 * (r * k) + 21 / 32 * (k * k) := by
      dsimp only [rP4, L]; ring
    have h4' := h4 p1 pH q2 qH
    rw [show p1 + pH = x0 by dsimp only [x0, pH]; ring,
      show q2 + qH = s0 by dsimp only [s0, qH]; ring] at h4'
    have h3 : L p1 pH q2 qH - (g1 + g2 + g3 + g4) =
        3 / 4 * (p1 * p4) + 3 / 4 * (p2 * p34) + 3 / 8 * (p34 * p34) - 15 / 16 * (p1 ^ 2 * p34) +
        15 / 8 * (p1 * q4) + 15 / 8 * (p2 * qH) + 15 / 8 * (p34 * s0) := by
      dsimp only [L, g1, g2, g3, g4, pH, qH, p34]; ring
    linarith only [h4', h3]
  rw [hid]; clear x0 g1 g2 g3 g4 hid
  have hdR : |p1| ≤ 4 * u ^ 1 := by simpa only [pow_one] using hp1
  have f {c : ℝ} (hc : 0 ≤ c) {A B CA CB : ℝ} {m n : ℕ} (hA : |A| ≤ CA * u ^ m)
      (hB : |B| ≤ CB * u ^ n) (h : Nat.ble 5 (m + n) = true := by rfl) := mQU hc (hpm hA hB h)
  have hu5 : 0 ≤ u ^ 5 := pnn hu 5
  have g1 := (abAU (abAU (abSU (abAU (abAU (f (q0 3 4) hdR hp4) (f (q0 3 4) hp2 hp34))
    (f (q0 3 8) hp34 hp34)) (f (q0 15 16) hp12 hp34)) (f (q0 15 8) hdR hq4))
    (f (q0 15 8) hp2 hqH)).trans (mlr (by norm_num : _ ≤ (10000 : ℝ)) hu5)
  have g2 := (abAU (abAU (abAU (abSU (abSU (abAU g1 (f (q0 15 8) hp34 hs0_le))
    (f (q0 15 16) hdR hpH2)) (f (q0 5 16) hpH hpH2)) (f (q0 35 32) hp13 hpH))
    (f (q0 105 64) hp12 hpH2)) (f (q0 35 32) hdR hpH3)).trans
    (mlr (by norm_num : _ ≤ (50000 : ℝ)) hu5)
  exact (abAU (abAU (abSU (abSU (abSU (abAU g2 (f (q0 35 128) hpH2 hpH2))
    (f (q0 105 32) hp12 hqH)) (f (q0 105 16) hp1H hs0_le)) (f (q0 105 32) hpH2 hs0_le))
    (f (q0 21 16) hq2 hqH)) (f (q0 21 32) hqH hqH)).trans (mlr (by norm_num) hu5)
private lemma resp_4t {e d K1 K2 K3 K4 : Vec3} {R t : ℝ}
    (he : ‖e‖ = 1) (hR : 0 ≤ R) (ht : 0 ≤ t) (hRt : R * t ≤ 1 / 40)
    (hd : ‖d‖ ≤ 5 * (R * t))
    (hK1 : ‖K1‖ ≤ 4 * R) (hK2 : ‖K2‖ ≤ 12 * R ^ 2)
    (hK3 : ‖K3‖ ≤ 34 * R ^ 3) (hK4 : ‖K4‖ ≤ 93 * R ^ 4)
    (hrem : ‖d - (t • K1 + t ^ 2 • K2 + t ^ 3 • K3 + t ^ 4 • K4)‖ ≤ 40000 * (R * t) ^ 5) :
    let a1 := inner ℝ K1 e; let a2 := inner ℝ K2 e; let a3 := inner ℝ K3 e; let a4 := inner ℝ K4 e
    let b1 := K1 - a1 • e; let b2 := K2 - a2 • e; let b3 := K3 - a3 • e
    let psi1 := -(1 / 2 : ℝ) * a1; let psi2 := -(1 / 2 : ℝ) * a2 + 3 / 8 * a1 ^ 2 - 3 / 4 * ‖b1‖ ^ 2
    let psi3 := -(1 / 2 : ℝ) * a3 + 3 / 4 * a1 * a2 - 3 / 2 * inner ℝ b1 b2 -
      5 / 16 * a1 ^ 3 + 15 / 8 * a1 * ‖b1‖ ^ 2
    let psi4 := -(1 / 2 : ℝ) * a4 + (3 / 8 * a2 ^ 2 - 3 / 4 * ‖b2‖ ^ 2) +
      (3 / 4 * a1 * a3 - 3 / 2 * inner ℝ b1 b3) +
      (-(15 / 16 : ℝ) * a1 ^ 2 * a2 + 15 / 8 * a2 * ‖b1‖ ^ 2 + 15 / 4 * a1 * inner ℝ b1 b2) +
      (35 / 128 * a1 ^ 4 - 105 / 32 * a1 ^ 2 * ‖b1‖ ^ 2 + 21 / 32 * ‖b1‖ ^ 4)
    |inner ℝ (e + d) e / (‖e + d‖ * sqrt ‖e + d‖) - 1 -
        (psi1 * t + psi2 * t ^ 2 + psi3 * t ^ 3 + psi4 * t ^ 4)| ≤
      200000000 * (R * t) ^ 5 := by
  intro a1 a2 a3 a4 b1 b2 b3 psi1 psi2 psi3 psi4; let u : ℝ := R * t
  have hu : 0 ≤ u := mnn hR ht
  have hpm {A B CA CB : ℝ} {m n : ℕ} (hA : |A| ≤ CA * u ^ m) (hB : |B| ≤ CB * u ^ n)
      (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (hmn : 5 ≤ m + n) : |A * B| ≤ CA * CB * u ^ 5 := by
    rw [abs_mul]
    calc |A| * |B| ≤ (CA * u ^ m) * (CB * u ^ n) :=
          mul_le_mul hA hB (ann _) (mnn hCA (pnn hu m))
      _ = CA * CB * (u ^ 5 * u ^ (m + n - 5)) := by
          rw [show (CA * u ^ m) * (CB * u ^ n) = CA * CB * (u ^ m * u ^ n) by ring,
            ← pow_add, ← pow_add, Nat.add_sub_of_le hmn]
      _ ≤ CA * CB * (u ^ 5 * 1) := mll
          (mll (pow_le_one₀ hu (by linarith)) (pnn hu 5))
          (mnn hCA hCB)
      _ = CA * CB * u ^ 5 := by ring
  have hrr := (rad_app he (by linarith : ‖d‖ ≤ 1 / 8)).trans
    ((mll (pl0 (norm_nonneg d) hd 5) (n0 _)).trans_eq
      (show 60000 * (5 * u) ^ 5 = 187500000 * u ^ 5 by ring))
  let x : ℝ := inner ℝ d e; let x0 : ℝ := a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4
  let s : ℝ := ‖d‖ ^ 2 - x ^ 2; let bp : Vec3 := d - x • e; let b4 : Vec3 := K4 - a4 • e
  let bp0 : Vec3 := t • b1 + t ^ 2 • b2 + t ^ 3 • b3 + t ^ 4 • b4
  let s0 : ℝ := ‖b1‖ ^ 2 * t ^ 2 + 2 * inner ℝ b1 b2 * t ^ 3 +
    (‖b2‖ ^ 2 + 2 * inner ℝ b1 b3) * t ^ 4
  have hproj (v : Vec3) : ‖v - (inner ℝ v e) • e‖ ≤ ‖v‖ := by
    have hsq : ‖v - (inner ℝ v e) • e‖ ^ 2 = ‖v‖ ^ 2 - (inner ℝ v e) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_eq_abs, he, mul_one, isr, sq_abs]; ring
    rw [← sqrt_sq (norm_nonneg _), ← sqrt_sq (norm_nonneg v)]
    exact sqrt_le_sqrt (by linarith [s0n (inner ℝ v e)])
  have hbK (v : Vec3) : |inner ℝ v e| ≤ ‖v‖ := by simpa only [he, mul_one] using ain v e
  have ha1 : |a1| ≤ 4 * R := (hbK K1).trans hK1
  have ha2 : |a2| ≤ 12 * R ^ 2 := (hbK K2).trans hK2
  have ha3 : |a3| ≤ 34 * R ^ 3 := (hbK K3).trans hK3
  have ha4 : |a4| ≤ 93 * R ^ 4 := (hbK K4).trans hK4
  have hb1 : ‖b1‖ ≤ 4 * R := (hproj K1).trans hK1
  have hb2 : ‖b2‖ ≤ 12 * R ^ 2 := (hproj K2).trans hK2
  have hb3 : ‖b3‖ ≤ 34 * R ^ 3 := (hproj K3).trans hK3
  have hb4 : ‖b4‖ ≤ 93 * R ^ 4 := (hproj K4).trans hK4; have hp1 : |a1 * t| ≤ 4 * u := by
    rw [abs_mul, abs_of_nonneg ht]; exact (mlr ha1 ht).trans_eq (by ring)
  have hp2 : |a2 * t ^ 2| ≤ 12 * u ^ 2 := by
    rw [abs_mul, abs_of_nonneg (s0n t)]
    exact (mlr ha2 (s0n t)).trans_eq (by dsimp only [u]; ring)
  have hp3 : |a3 * t ^ 3| ≤ 34 * u ^ 3 := by
    rw [abs_mul, abs_of_nonneg (pnn ht 3)]
    exact (mlr ha3 (pnn ht 3)).trans_eq (by dsimp only [u]; ring)
  have hp4 : |a4 * t ^ 4| ≤ 93 * u ^ 4 := by
    rw [abs_mul, abs_of_nonneg (pnn ht 4)]
    exact (mlr ha4 (pnn ht 4)).trans_eq (by dsimp only [u]; ring)
  have hq2 : |‖b1‖ ^ 2 * t ^ 2| ≤ 16 * u ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact (mlr (pl0 (norm_nonneg _) hb1 2)
      (s0n t)).trans_eq (by dsimp only [u]; ring)
  have hq3 : |2 * inner ℝ b1 b2 * t ^ 3| ≤ 96 * u ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (pnn ht 3)]
    have h12 := (ain b1 b2).trans
      (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity))
    calc 2 * |inner ℝ b1 b2| * t ^ 3 ≤ 2 * (4 * R * (12 * R ^ 2)) * t ^ 3 :=
          mlr (by linarith) (pnn ht 3)
      _ = 96 * u ^ 3 := by dsimp only [u]; ring
  have hq4 : |(‖b2‖ ^ 2 + 2 * inner ℝ b1 b3) * t ^ 4| ≤ 416 * u ^ 4 := by
    rw [abs_mul, abs_of_nonneg (pnn ht 4)]
    have hb22 : ‖b2‖ ^ 2 ≤ 144 * R ^ 4 :=
      (pl0 (norm_nonneg b2) hb2 2).trans_eq (by ring)
    have hb13 : |inner ℝ b1 b3| ≤ 136 * R ^ 4 := (ain b1 b3).trans
      ((mul_le_mul hb1 hb3 (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hsum : |‖b2‖ ^ 2 + 2 * inner ℝ b1 b3| ≤ 416 * R ^ 4 := (abs_add_le _ _).trans
      (by rw [abs_of_nonneg (s0n _), abs_mul,
            abs_of_pos zero_lt_two]; linarith)
    exact (mlr hsum (pnn ht 4)).trans_eq (by dsimp only [u]; ring)
  have heN : |x| ≤ 5 * u := (hbK d).trans hd; have hhx : |x0| ≤ 5 * u := by
    have htri : |x0| ≤ |a1 * t| + |a2 * t ^ 2| + |a3 * t ^ 3| + |a4 * t ^ 4| :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have hu2 : u ^ 2 ≤ (1 / 40 : ℝ) * u := by rw [sq]; exact mlr hRt hu
    have hu3 : u ^ 3 ≤ (1 / 40 : ℝ) * u ^ 2 := by rw [pow_succ']; exact mlr hRt (s0n u)
    have hu4 : u ^ 4 ≤ (1 / 40 : ℝ) * u ^ 3 := by rw [pow_succ']; exact mlr hRt (pnn hu 3)
    exact htri.trans (by linarith only [hp1, hp2, hp3, hp4, hu2, hu3, hu4, hu])
  have hfR : |x - x0| ≤ 40000 * u ^ 5 := by
    have heq : x - x0 = inner ℝ (d - (t • K1 + t ^ 2 • K2 + t ^ 3 • K3 + t ^ 4 • K4)) e := by
      simp only [x, x0, a1, a2, a3, a4, isL, ial, isl]; ring
    rw [heq]; exact (hbK _).trans hrem
  have hbJ : s = ‖bp‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_eq_abs, he, mul_one, isr, sq_abs]; simp only [s, x]; ring
  have hhq : |s| ≤ 25 * u ^ 2 := by
    rw [hbJ, abs_of_nonneg (s0n _)]; have hbp : ‖bp‖ ≤ 5 * u := (hproj d).trans hd
    exact (pl0 (norm_nonneg bp) hbp 2).trans_eq (by ring)
  have hao (m : ℕ) : u ^ (m + 1) ≤ (1 / 40 : ℝ) * u ^ m := by
    rw [pow_succ']; exact mlr hRt (pnn hu m)
  have hs0_le : |s0| ≤ 25 * u ^ 2 := by
    have hq3' : |2 * inner ℝ b1 b2 * t ^ 3| ≤ (96 / 40 : ℝ) * u ^ 2 :=
      hq3.trans (by linarith [hao 2])
    have hq4' : |(‖b2‖ ^ 2 + 2 * inner ℝ b1 b3) * t ^ 4| ≤ (416 / 1600 : ℝ) * u ^ 2 :=
      hq4.trans (by linarith [hao 2, hao 3])
    exact (ab3 _ _ _).trans
      (by linarith [hq2, hq3', hq4', s0n u])
  have heV : |s - s0| ≤ 500000 * u ^ 5 := by
    let dr : Vec3 := d - (t • K1 + t ^ 2 • K2 + t ^ 3 • K3 + t ^ 4 • K4)
    have hfb : bp - bp0 = dr - (inner ℝ dr e) • e := by
      have h0 : bp0 = (t • K1 + t ^ 2 • K2 + t ^ 3 • K3 + t ^ 4 • K4) -
          (inner ℝ (t • K1 + t ^ 2 • K2 + t ^ 3 • K3 + t ^ 4 • K4) e) • e := by
        dsimp only [bp0, b1, b2, b3, b4, a1, a2, a3, a4]
        simp only [ial, isl, smul_sub, add_smul, smul_smul]; abel
      dsimp only [bp, x]; rw [h0]; dsimp only [dr]; rw [isL, sub_smul]; abel
    have hdT : ‖bp - bp0‖ ≤ 40000 * u ^ 5 := by rw [hfb]; exact (hproj dr).trans hrem
    have hgT : ‖bp0‖ ≤ 5 * u := by
      have hk (m : ℕ) (C : ℝ) (v : Vec3) (hv : ‖v‖ ≤ C * R ^ m) : ‖(t ^ m) • v‖ ≤ C * u ^ m := by
        rw [norm_smul, norm_eq_abs, abs_of_nonneg (pnn ht m)]
        exact (mll hv (pnn ht m)).trans_eq
          (by dsimp only [u]; rw [mul_pow]; ring)
      have c1 := hk 1 4 b1 (by simpa only [pow_one] using hb1); simp only [pow_one] at c1
      have c2 := hk 2 12 b2 hb2; have c3 := hk 3 34 b3 hb3; have c4 := hk 4 93 b4 hb4
      exact ((nm4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add c1 c2) c3) c4)).trans
        (by linarith [hao 1, hao 2, hao 3])
    have h1 : |s - ‖bp0‖ ^ 2| ≤ 400000 * u ^ 5 := by
      rw [hbJ, show ‖bp‖ ^ 2 - ‖bp0‖ ^ 2 = (‖bp‖ - ‖bp0‖) * (‖bp‖ + ‖bp0‖) by ring, abs_mul]
      have hbp : ‖bp‖ ≤ 5 * u := (hproj d).trans hd
      exact (mul_le_mul ((abs_norm_sub_norm_le bp bp0).trans hdT)
        (by rw [abs_of_nonneg (by positivity)]; linarith : |‖bp‖ + ‖bp0‖| ≤ 10)
        (ann _) (by positivity)).trans_eq (by ring)
    have h2 : |‖bp0‖ ^ 2 - s0| ≤ 100000 * u ^ 5 := by
      have hexp : ‖bp0‖ ^ 2 - s0 = 2 * (inner ℝ b1 b4 * t ^ 5) + 2 * (inner ℝ b2 b3 * t ^ 5) +
          ‖b3‖ ^ 2 * t ^ 6 + 2 * (inner ℝ b2 b4 * t ^ 6) +
          2 * (inner ℝ b3 b4 * t ^ 7) + ‖b4‖ ^ 2 * t ^ 8 := by
        have h12 : ‖t • b1 + t ^ 2 • b2‖ ^ 2 = ‖b1‖ ^ 2 * t ^ 2 + 2 * inner ℝ b1 b2 * t ^ 3 +
            ‖b2‖ ^ 2 * t ^ 4 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_nonneg ht,
            abs_of_nonneg (s0n t), isl, isr]; ring
        have h13 : ‖t • b1 + t ^ 2 • b2 + t ^ 3 • b3‖ ^ 2 = ‖t • b1 + t ^ 2 • b2‖ ^ 2 +
            2 * inner ℝ b1 b3 * t ^ 4 + 2 * (inner ℝ b2 b3 * t ^ 5) + ‖b3‖ ^ 2 * t ^ 6 := by
          rw [norm_add_sq_real, norm_smul, norm_eq_abs, abs_of_nonneg (pnn ht 3), ial, isl, isl,
            isr, isr]; ring
        have h14 : ‖bp0‖ ^ 2 = ‖t • b1 + t ^ 2 • b2 + t ^ 3 • b3‖ ^ 2 +
            2 * (inner ℝ b1 b4 * t ^ 5) + 2 * (inner ℝ b2 b4 * t ^ 6) +
            2 * (inner ℝ b3 b4 * t ^ 7) + ‖b4‖ ^ 2 * t ^ 8 := by
          dsimp only [bp0]; rw [norm_add_sq_real, norm_smul, norm_eq_abs, abs_of_nonneg (pnn ht 4),
            ial, ial, isl, isl, isl, isr, isr, isr]; ring
        rw [h14, h13, h12]; dsimp only [s0]; ring
      have hij {v w : Vec3} {Cv Cw : ℝ} {p q : ℕ} (hCv : 0 ≤ Cv) (hCw : 0 ≤ Cw)
          (hv : ‖v‖ ≤ Cv * R ^ p) (hw : ‖w‖ ≤ Cw * R ^ q) (hpq : 5 ≤ p + q) :
          |inner ℝ v w * t ^ (p + q)| ≤ Cv * Cw * u ^ 5 := by
        have hvt : |‖v‖ * t ^ p| ≤ Cv * u ^ p := by
          rw [abs_of_nonneg (by positivity)]
          exact (mlr hv (pnn ht p)).trans_eq (by dsimp only [u]; ring)
        have hwt : |‖w‖ * t ^ q| ≤ Cw * u ^ q := by
          rw [abs_of_nonneg (by positivity)]
          exact (mlr hw (pnn ht q)).trans_eq (by dsimp only [u]; ring)
        rw [abs_mul, abs_of_nonneg (pnn ht _)]
        calc |inner ℝ v w| * t ^ (p + q) ≤ (‖v‖ * ‖w‖) * t ^ (p + q) :=
              mlr (ain v w) (pnn ht _)
          _ = |(‖v‖ * t ^ p) * (‖w‖ * t ^ q)| := by
              rw [abs_of_nonneg (by positivity), pow_add]; ring
          _ ≤ Cv * Cw * u ^ 5 := hpm hvt hwt hCv hCw hpq
      have hhm : ‖b1‖ ≤ 4 * R ^ 1 := by simpa only [pow_one] using hb1
      have e14 := hij (p := 1) (q := 4) (n0 4) (n0 93) hhm hb4 (Nat.le_refl 5)
      have e23 := hij (n0 12) (n0 34) hb2 hb3 (Nat.le_refl 5)
      have e33 : |‖b3‖ ^ 2 * t ^ 6| ≤ 34 * 34 * u ^ 5 := by
        simpa only [isn] using hij (n0 34) (n0 34) hb3 hb3 (bL rfl)
      have e24 := hij (n0 12) (n0 93) hb2 hb4 (Nat.le_succ 5)
      have e34 := hij (n0 34) (n0 93) hb3 hb4 (bL rfl)
      have e44 : |‖b4‖ ^ 2 * t ^ 8| ≤ 93 * 93 * u ^ 5 := by
        simpa only [isn] using hij (n0 93) (n0 93) hb4 hb4 (bL rfl)
      rw [hexp]; refine (ab6 _ _ _ _ _ _).trans ?_
      simp only [abs_mul (2 : ℝ), abs_of_pos (zero_lt_two' ℝ)]
      linarith only [e14, e23, e33, e24, e34, e44, pnn hu 5]
    linarith only [abs_sub_le s (‖bp0‖ ^ 2) s0, h1, h2]
  have hlip : |rP4 x s - rP4 x0 s0| ≤ 2000000 * u ^ 5 := by
    have hxu : |x| ≤ 1 / 8 := by linarith
    have hx0u : |x0| ≤ 1 / 8 := by linarith
    have hhy : u ^ 2 ≤ 1 / 1600 := (pl0 hu hRt 2).trans_eq (by norm_num)
    have hsu : |s| ≤ 1 / 64 := hhq.trans (by linarith)
    have hs0u : |s0| ≤ 1 / 64 := hs0_le.trans (by linarith)
    have hfac : rP4 x s - rP4 x0 s0 = (x - x0) * (-(1 / 2 : ℝ) + 3 / 8 * (x + x0) -
          5 / 16 * (x ^ 2 + x * x0 + x0 ^ 2) + 15 / 8 * s +
          35 / 128 * ((x + x0) * (x ^ 2 + x0 ^ 2)) - 105 / 32 * ((x + x0) * s)) +
        (s - s0) * (-(3 / 4 : ℝ) + 15 / 8 * x0 - 105 / 32 * x0 ^ 2 + 21 / 32 * (s + s0)) :=
      rp4_sub x x0 s s0
    have hx2 : x ^ 2 ≤ 1 / 64 := by
      rw [← sq_abs]; exact (pl0 (ann x) hxu 2).trans_eq (by norm_num)
    have hx02 : x0 ^ 2 ≤ 1 / 64 := by
      rw [← sq_abs]; exact (pl0 (ann x0) hx0u 2).trans_eq (by norm_num)
    have hxx0 : |x * x0| ≤ 1 / 64 := by
      rw [abs_mul]; exact (mul_le_mul hxu hx0u (ann _) (by norm_num)).trans_eq (by norm_num)
    have hxxs : |x + x0| ≤ 1 / 4 := (abs_add_le _ _).trans (by linarith)
    have hpr1 : |(x + x0) * (x ^ 2 + x0 ^ 2)| ≤ 1 / 128 := by
      have hss : 0 ≤ x ^ 2 + x0 ^ 2 := add_nonneg (s0n x) (s0n x0)
      rw [abs_mul, abs_of_nonneg hss]
      exact (mul_le_mul hxxs (by linarith : x ^ 2 + x0 ^ 2 ≤ 1 / 32) hss
        (by norm_num)).trans_eq (by norm_num)
    have hpr2 : |(x + x0) * s| ≤ 1 / 256 := by
      rw [abs_mul]; exact (mul_le_mul hxxs hsu (ann _) (by norm_num)).trans_eq (by norm_num)
    have hc1 : |-(1 / 2 : ℝ) + 3 / 8 * (x + x0) - 5 / 16 * (x ^ 2 + x * x0 + x0 ^ 2) + 15 / 8 * s +
        35 / 128 * ((x + x0) * (x ^ 2 + x0 ^ 2)) - 105 / 32 * ((x + x0) * s)| ≤ 2 := by
      have hq3 : |x ^ 2 + x * x0 + x0 ^ 2| ≤ 3 / 64 :=
        (abA (abA ((abs_of_nonneg (s0n x)).trans_le hx2) hxx0)
          ((abs_of_nonneg (s0n x0)).trans_le hx02)).trans_eq (by norm_num)
      exact (abS (abA (abA (abS (abA (by norm_num : |-(1 / 2 : ℝ)| ≤ 1 / 2) (mQ (q0 3 8) hxxs))
        (mQ (q0 5 16) hq3)) (mQ (q0 15 8) hsu)) (mQ (q0 35 128) hpr1))
        (mQ (q0 105 32) hpr2)).trans (by norm_num)
    have hc2 : |-(3 / 4 : ℝ) + 15 / 8 * x0 - 105 / 32 * x0 ^ 2 + 21 / 32 * (s + s0)| ≤ 2 :=
      (abA (abS (abA (by norm_num : |-(3 / 4 : ℝ)| ≤ 3 / 4) (mQ (q0 15 8) hx0u))
        (mQ (q0 105 32) ((abs_of_nonneg (s0n x0)).trans_le hx02)))
        (mQ (q0 21 32) (abA hsu hs0u))).trans (by norm_num)
    have hu5 : 0 ≤ u ^ 5 := pnn hu 5
    rw [hfac]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul hfR hc1 (ann _) (mnn (n0 _) hu5))
      (mul_le_mul heV hc2 (ann _) (mnn (n0 _) hu5))).trans (by linarith only [hu5])
  have htrunc : |rP4 x0 s0 -
      (psi1 * t + psi2 * t ^ 2 + psi3 * t ^ 3 + psi4 * t ^ 4)| ≤ 10000000 * u ^ 5 := by
    have h := resp_tr hu hRt hp1 hp2 hp3 hp4 hq2 hq3 hq4 hs0_le
    have e1 : psi1 * t = -(1 / 2 : ℝ) * (a1 * t) := by dsimp only [psi1]; ring
    have e2 : psi2 * t ^ 2 = -(1 / 2 : ℝ) * (a2 * t ^ 2) + 3 / 8 * (a1 * t) ^ 2 -
        3 / 4 * (‖b1‖ ^ 2 * t ^ 2) := by dsimp only [psi2]; ring
    have e3 : psi3 * t ^ 3 = -(1 / 2 : ℝ) * (a3 * t ^ 3) + 3 / 4 * (a1 * t) * (a2 * t ^ 2) -
        3 / 4 * (2 * inner ℝ b1 b2 * t ^ 3) - 5 / 16 * (a1 * t) ^ 3 +
        15 / 8 * (a1 * t) * (‖b1‖ ^ 2 * t ^ 2) := by dsimp only [psi3]; ring
    have e4 : psi4 * t ^ 4 = -(1 / 2 : ℝ) * (a4 * t ^ 4) + 3 / 8 * (a2 * t ^ 2) ^ 2 +
        3 / 4 * (a1 * t) * (a3 * t ^ 3) - 3 / 4 * ((‖b2‖ ^ 2 + 2 * inner ℝ b1 b3) * t ^ 4) -
        15 / 16 * (a1 * t) ^ 2 * (a2 * t ^ 2) + 15 / 8 * (a2 * t ^ 2) * (‖b1‖ ^ 2 * t ^ 2) +
        15 / 8 * (a1 * t) * (2 * inner ℝ b1 b2 * t ^ 3) + 35 / 128 * (a1 * t) ^ 4 -
        105 / 32 * (a1 * t) ^ 2 * (‖b1‖ ^ 2 * t ^ 2) +
        21 / 32 * (‖b1‖ ^ 2 * t ^ 2) ^ 2 := by dsimp only [psi4]; ring
    rwa [e1, e2, e3, e4]
  have hfull : inner ℝ (e + d) e / (‖e + d‖ * sqrt ‖e + d‖) - 1 -
      (psi1 * t + psi2 * t ^ 2 + psi3 * t ^ 3 + psi4 * t ^ 4) =
      (inner ℝ (e + d) e / (‖e + d‖ * sqrt ‖e + d‖) - 1 - rP4 x s) +
      (rP4 x s - rP4 x0 s0) +
      (rP4 x0 s0 - (psi1 * t + psi2 * t ^ 2 + psi3 * t ^ 3 + psi4 * t ^ 4)) := by ring
  rw [hfull]; exact (abAU (abAU hrr hlip) htrunc).trans
    (mlr (by norm_num) (pnn hu 5))
private noncomputable def mVc (Q : Matrix (Fin 3) (Fin 3) ℝ) (u : Vec3) : Vec3 := toEuclideanLin Q u
private lemma mv_app (Q : Matrix (Fin 3) (Fin 3) ℝ) (u : Vec3) (i : Fin 3) :
    mVc Q u i = ∑ j : Fin 3, Q i j * u j := by
  simp only [mVc, toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
private lemma inn_mvec (Q : Matrix (Fin 3) (Fin 3) ℝ) (v u : Vec3) :
    inner ℝ v (mVc Q u) = ∑ i : Fin 3, ∑ j : Fin 3, v i * Q i j * u j := by
  rw [PiLp.inner_apply]; refine sum_congr rfl fun i _ => ?_
  rw [mv_app]; simp only [RCLike.inner_apply, conj_trivial]; rw [sum_mul]
  exact sum_congr rfl fun j _ => by ring
private lemma inn_mv (Q : Matrix (Fin 3) (Fin 3) ℝ) (u : Vec3) :
    inner ℝ u (mVc Q u) = quadForm Q u :=
  inn_mvec Q u u
private lemma v3_nsq (z : Vec3) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, sq_sqrt (sum_nonneg fun i _ => s0n _), sum_univ_three]
  simp only [norm_eq_abs, sq_abs]
private lemma v3_inn (u v : Vec3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma quad_stb {rho : Vec3 → ℝ} {c : Vec3} {R : ℝ}
    (hint : Integrable rho) (_hnn : ∀ x, 0 ≤ rho x)
    (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0) (ref : Vec3) :
    let Q := quadrupoleTensor rho ref
    (∀ i j : Fin 3, Integrable (fun x : Vec3 =>
      rho x * (3 * (x - ref) i * (x - ref) j - if i = j then ‖x - ref‖ ^ 2 else 0))) ∧
    (∀ i j : Fin 3, Q i j = Q j i) ∧
    (∑ i : Fin 3, Q i i = 0) := by
  intro Q; let S : ℝ := max R 0 + ‖c - ref‖
  have hS : 0 ≤ S := add_nonneg (le_max_right R 0) (norm_nonneg _)
  have hap : ∀ i j : Fin 3, Integrable (fun x : Vec3 =>
      rho x * (3 * (x - ref) i * (x - ref) j - if i = j then ‖x - ref‖ ^ 2 else 0)) := by
    intro i j
    have hmeas : AEStronglyMeasurable (fun x : Vec3 =>
        rho x * (3 * (x - ref) i * (x - ref) j - if i = j then ‖x - ref‖ ^ 2 else 0))
        volume := by
      refine hint.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      have hci : Continuous (fun x : Vec3 => (x - ref) i) :=
        (cAp i).comp (continuous_id.sub continuous_const)
      have hcj : Continuous (fun x : Vec3 => (x - ref) j) :=
        (cAp j).comp (continuous_id.sub continuous_const)
      refine ((continuous_const.mul hci).mul hcj).sub ?_
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; exact (continuous_id.sub continuous_const).norm.pow 2
      · simp only [hij, ↓reduceIte]; exact continuous_const
    refine Integrable.mono' (cmI hint.norm (4 * S ^ 2)) hmeas
      (of_forall fun x => ?_)
    by_cases hx : ‖x - c‖ ≤ R
    · have hxr : ‖x - ref‖ ≤ S := by
        rw [show x - ref = (x - c) + (c - ref) by abel]
        exact (norm_add_le _ _).trans (add_le_add (hx.trans (le_max_left R 0)) le_rfl)
      have hci : |(x - ref) i| ≤ S := (PiLp.norm_apply_le (x - ref) i).trans hxr
      have hcj : |(x - ref) j| ≤ S := (PiLp.norm_apply_le (x - ref) j).trans hxr
      have h1 : |3 * (x - ref) i * (x - ref) j| ≤ 3 * S ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 3)]
        have := mul_le_mul hci hcj (ann _) hS; linarith
      have h2 : |if i = j then ‖x - ref‖ ^ 2 else (0 : ℝ)| ≤ S ^ 2 := by
        split_ifs
        · rw [abs_of_nonneg (s0n _)]; exact pl0 (norm_nonneg _) hxr 2
        · simp only [abs_zero]; exact s0n S
      rw [norm_eq_abs, abs_mul, mul_comm]
      exact mlr ((abs_sub _ _).trans (by linarith)) (ann _)
    · simp only [hsupp x (lt_of_not_ge hx), zero_mul, norm_zero, mul_zero, le_rfl]
  refine ⟨hap, fun i j => ?_, ?_⟩
  · simp only [Q, quadrupoleTensor]; congr 1; refine congr_arg _ (funext fun x => ?_)
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij; simp only [hij, hji, ↓reduceIte]; ring
  · dsimp only [Q, quadrupoleTensor]
    rw [sum_univ_three, ← mul_add, ← iaddR (hap 0 0) (hap 1 1),
      ← mul_add, ← iaddR (addI (hap 0 0) (hap 1 1)) (hap 2 2)]
    have hzero : (fun x : Vec3 =>
        rho x * (3 * (x - ref) 0 * (x - ref) 0 - if (0 : Fin 3) = 0 then ‖x - ref‖ ^ 2 else 0) +
        rho x * (3 * (x - ref) 1 * (x - ref) 1 - if (1 : Fin 3) = 1 then ‖x - ref‖ ^ 2 else 0) +
        rho x * (3 * (x - ref) 2 * (x - ref) 2 - if (2 : Fin 3) = 2 then ‖x - ref‖ ^ 2 else 0)) =
        fun _ => 0 := by
      funext x; simp only [↓reduceIte, v3_nsq]; ring
    rw [hzero, izR, mul_zero]
private lemma qf_sq_le (Q : Matrix (Fin 3) (Fin 3) ℝ) (htr : ∑ i : Fin 3, Q i i = 0) (p : Vec3) :
    quadForm Q p ^ 2 ≤ (2 / 3 : ℝ) * frobNormSq Q * ‖p‖ ^ 4 := by
  let P : Fin 3 × Fin 3 → ℝ := fun ij =>
    p ij.1 * p ij.2 - (1 / 3 : ℝ) * (if ij.1 = ij.2 then ‖p‖ ^ 2 else 0)
  let Qf : Fin 3 × Fin 3 → ℝ := fun ij => Q ij.1 ij.2
  have htr3 : Q 0 0 + Q 1 1 + Q 2 2 = 0 := by simpa only [sum_univ_three] using htr
  have hdot : ∑ ij : Fin 3 × Fin 3, Qf ij * P ij = quadForm Q p := by
    rw [Fintype.sum_prod_type]; dsimp only [Qf, P, quadForm]; simp_rw [mul_sub, sum_sub_distrib]
    have h0 : (∑ x : Fin 3, ∑ y : Fin 3,
        Q x y * ((1 / 3 : ℝ) * if x = y then ‖p‖ ^ 2 else 0)) = 0 := by
      simp only [sum_univ_three, ↓reduceIte, reduceEq]
      trans 1 / 3 * ‖p‖ ^ 2 * (Q 0 0 + Q 1 1 + Q 2 2)
      · ring
      · rw [htr3, mul_zero]
    rw [h0, sub_zero]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hQ2 : ∑ ij : Fin 3 × Fin 3, Qf ij ^ 2 = frobNormSq Q := by rw [Fintype.sum_prod_type]; rfl
  have hP2 : ∑ ij : Fin 3 × Fin 3, P ij ^ 2 = (2 / 3 : ℝ) * ‖p‖ ^ 4 := by
    rw [Fintype.sum_prod_type]
    simp only [P, sum_univ_three, ↓reduceIte, reduceEq,
      show ‖p‖ ^ 4 = (‖p‖ ^ 2) ^ 2 by ring, v3_nsq]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3)) Qf P
  rw [hdot, hQ2, hP2] at hcs; linarith
private lemma qAx {rho : Vec3 → ℝ} {c : Vec3} {R : ℝ} (hint : Integrable rho) (hnn : ∀ x, 0 ≤ rho x)
    (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0) (hm : 0 < totalMass rho) :
    let p := centerOfMass rho - c; let Q := quadrupoleTensor rho c; let Qc := centralQuadrupole rho
    (∀ i j : Fin 3, Q i j = Qc i j + (3 * p i * p j - if i = j then ‖p‖ ^ 2 else 0)) ∧
    frobNormSq Q = frobNormSq Qc + 6 * quadForm Qc p + 6 * ‖p‖ ^ 4 ∧
    quadForm Q p = quadForm Qc p + 2 * ‖p‖ ^ 4 ∧
    quadrupoleDipoleCoeff rho c =
      -(3 / 80 : ℝ) * frobNormSq Q + (3 / 8 : ℝ) * quadForm Q p - (21 / 40 : ℝ) * ‖p‖ ^ 4 ∧
    ‖p‖ ≤ max R 0 ∧
    frobNormSq Q ≤ 6 * max R 0 ^ 4 ∧
    |quadrupoleDipoleCoeff rho c| ≤ (3 / 2 : ℝ) * max R 0 ^ 4 := by
  intro p Q Qc; let R' : ℝ := max R 0; have hR' : 0 ≤ R' := le_max_right R 0
  have hdk : totalMass rho ≠ 0 := hm.ne'
  have hiPs : Integrable (fun x : Vec3 => rho x • (x - c)) := by
    refine Integrable.mono' (cmI hint.norm R')
      (hint.aestronglyMeasurable.smul (continuous_id.sub continuous_const).aestronglyMeasurable)
      (of_forall fun x => ?_)
    by_cases hx : ‖x - c‖ ≤ R
    · rw [norm_smul, mul_comm]; exact mlr (hx.trans (le_max_left R 0)) (norm_nonneg _)
    · rw [hsupp x (lt_of_not_ge hx), zero_smul, norm_zero, norm_zero, mul_zero]
  have haV : Integrable (fun x : Vec3 => rho x • x) :=
    (hiPs.add (smcV hint c)).congr (of_forall fun x => by
      simp only [Pi.add_apply, smul_sub, sub_add_cancel])
  have heh : (∫ x : Vec3, rho x • (x - c)) = totalMass rho • p := by
    have h1 : (∫ x : Vec3, rho x • (x - c)) = (∫ x : Vec3, rho x • x) - totalMass rho • c := by
      simp only [smul_sub]; rw [isubV haV (smcV hint c), iscV, totalMass]
    rw [h1]; simp only [p, centerOfMass, smul_sub, smul_smul, mc0 hdk, one_smul]
  have heb : Integrable (fun x : Vec3 => rho x • (x - centerOfMass rho)) :=
    (hiPs.sub (smcV hint p)).congr (of_forall fun x => by
      simp only [Pi.sub_apply, p, ← smul_sub]; congr 1; abel)
  have haw : ∀ k : Fin 3, (∫ x : Vec3, rho x * (x - centerOfMass rho) k) = 0 := by
    intro k; let pk : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) k
    have hclm : (∫ x : Vec3, rho x * (x - centerOfMass rho) k) =
        pk (∫ x : Vec3, rho x • (x - centerOfMass rho)) :=
      pk.integral_comp_comm heb
    have hv : (∫ x : Vec3, rho x • (x - centerOfMass rho)) = 0 := by
      have : (fun x : Vec3 => rho x • (x - centerOfMass rho)) =
          fun x => rho x • (x - c) - rho x • p := by
        funext x; simp only [p, ← smul_sub]; congr 1; abel
      rw [this, isubV hiPs (smcV hint p), heh, iscV, totalMass, sub_self]
    rw [hclm, hv, map_zero]
  have hac : ∀ k : Fin 3,
      Integrable (fun x : Vec3 => rho x * (x - centerOfMass rho) k) := fun k =>
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Vec3 →L[ℝ] ℝ).integrable_comp heb
  obtain ⟨hintQ, _, htrQ⟩ := quad_stb hint hnn hsupp c
  obtain ⟨hintQc, _, htrQc⟩ := quad_stb hint hnn hsupp (centerOfMass rho)
  have hshift : ∀ i j : Fin 3, Q i j = Qc i j + (3 * p i * p j - if i = j then ‖p‖ ^ 2 else 0) := by
    intro i j
    have hpt : ∀ x : Vec3, rho x * (3 * (x - c) i * (x - c) j - if i = j then ‖x - c‖ ^ 2 else 0) =
        rho x * (3 * (x - centerOfMass rho) i * (x - centerOfMass rho) j -
          if i = j then ‖x - centerOfMass rho‖ ^ 2 else 0) +
        (3 * p j * (rho x * (x - centerOfMass rho) i) +
          3 * p i * (rho x * (x - centerOfMass rho) j) -
          (if i = j then 2 * (p 0 * (rho x * (x - centerOfMass rho) 0) +
            p 1 * (rho x * (x - centerOfMass rho) 1) +
            p 2 * (rho x * (x - centerOfMass rho) 2)) else 0)) +
        (3 * p i * p j - if i = j then ‖p‖ ^ 2 else 0) * rho x := by
      intro x
      have hdcp : ∀ k : Fin 3, (x - c) k = (x - centerOfMass rho) k + p k := fun k => by
        simp only [p, sub_apply]; ring
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, v3_nsq, hdcp]; ring
      · simp only [hij, ↓reduceIte, hdcp]; ring
    have hiMd : Integrable (fun x : Vec3 => 3 * p j * (rho x * (x - centerOfMass rho) i) +
        3 * p i * (rho x * (x - centerOfMass rho) j) -
        (if i = j then 2 * (p 0 * (rho x * (x - centerOfMass rho) 0) +
          p 1 * (rho x * (x - centerOfMass rho) 1) +
          p 2 * (rho x * (x - centerOfMass rho) 2)) else 0)) := by
      refine subI (addI (cmI (hac i) _) (cmI (hac j) _)) ?_
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        exact (addI (addI (cmI (hac 0) _) (cmI (hac 1) _))
          (cmI (hac 2) _)).const_mul 2
      · simp only [hij, ↓reduceIte]; exact MeasureTheory.integrable_zero _ _ _
    have hmid0 : (∫ x : Vec3, 3 * p j * (rho x * (x - centerOfMass rho) i) +
        3 * p i * (rho x * (x - centerOfMass rho) j) -
        (if i = j then 2 * (p 0 * (rho x * (x - centerOfMass rho) 0) +
          p 1 * (rho x * (x - centerOfMass rho) 1) +
          p 2 * (rho x * (x - centerOfMass rho) 2)) else 0)) = 0 := by
      have hhh : Integrable (fun x : Vec3 =>
          if i = j then 2 * (p 0 * (rho x * (x - centerOfMass rho) 0) +
            p 1 * (rho x * (x - centerOfMass rho) 1) +
            p 2 * (rho x * (x - centerOfMass rho) 2)) else 0) := by
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]
          exact (addI (addI (cmI (hac 0) _) (cmI (hac 1) _))
            (cmI (hac 2) _)).const_mul 2
        · simp only [hij, ↓reduceIte]; exact MeasureTheory.integrable_zero _ _ _
      have hm_i : Integrable
          (fun x : Vec3 => 3 * p j * (rho x * (x - centerOfMass rho) i)) := cmI (hac i) _
      have hm_j : Integrable
          (fun x : Vec3 => 3 * p i * (rho x * (x - centerOfMass rho) j)) := cmI (hac j) _
      rw [isubR (addI hm_i hm_j) hhh, iaddR hm_i hm_j, icm, icm,
        haw i, haw j, mul_zero, mul_zero, add_zero, zero_sub, neg_eq_zero]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        have m0 : Integrable
            (fun x : Vec3 => p 0 * (rho x * (x - centerOfMass rho) 0)) := cmI (hac 0) _
        have m1 : Integrable
            (fun x : Vec3 => p 1 * (rho x * (x - centerOfMass rho) 1)) := cmI (hac 1) _
        have m2 : Integrable
            (fun x : Vec3 => p 2 * (rho x * (x - centerOfMass rho) 2)) := cmI (hac 2) _
        rw [icm, iaddR (addI m0 m1) m2, iaddR m0 m1, icm, icm, icm, haw 0, haw 1, haw 2]; ring
      · simp only [hij, ↓reduceIte, izR]
    dsimp only [Q, Qc, centralQuadrupole, quadrupoleTensor]
    have hlast : Integrable
        (fun x : Vec3 => (3 * p i * p j - if i = j then ‖p‖ ^ 2 else 0) * rho x) :=
      cmI hint _
    rw [show (fun x : Vec3 =>
        rho x * (3 * (x - c) i * (x - c) j - if i = j then ‖x - c‖ ^ 2 else 0)) = _ from
        funext hpt, iaddR (addI (hintQc i j) hiMd) hlast,
      iaddR (hintQc i j) hiMd, hmid0, add_zero, icm, mul_add]
    congr 1; change (totalMass rho)⁻¹ * (_ * totalMass rho) = _
    rw [← mul_assoc, mul_comm (totalMass rho)⁻¹, mul_assoc, ic0 hdk, mul_one]
  have htr3 : Qc 0 0 + Qc 1 1 + Qc 2 2 = 0 := by
    simpa only [Qc, centralQuadrupole, sum_univ_three] using htrQc
  have hfrob : frobNormSq Q = frobNormSq Qc + 6 * quadForm Qc p + 6 * ‖p‖ ^ 4 := by
    let D : Fin 3 → Fin 3 → ℝ := fun i j => 3 * p i * p j - if i = j then ‖p‖ ^ 2 else 0
    have hsp : frobNormSq Q = frobNormSq Qc + (∑ i : Fin 3, ∑ j : Fin 3, 2 * Qc i j * D i j) +
        ∑ i : Fin 3, ∑ j : Fin 3, D i j ^ 2 := by
      simp_rw [frobNormSq, hshift, show ∀ i j, 3 * p i * p j -
        (if i = j then ‖p‖ ^ 2 else 0) = D i j from fun _ _ => rfl, add_sq, sum_add_distrib]
    have hcr : (∑ i : Fin 3, ∑ j : Fin 3, 2 * Qc i j * D i j) = 6 * quadForm Qc p := by
      dsimp only [D]; simp_rw [mul_sub, sum_sub_distrib]
      have hd : (∑ i : Fin 3, ∑ j : Fin 3,
          2 * Qc i j * if i = j then ‖p‖ ^ 2 else 0) = 0 := by
        simp only [sum_univ_three, ↓reduceIte, reduceEq]
        trans 2 * ‖p‖ ^ 2 * (Qc 0 0 + Qc 1 1 + Qc 2 2)
        · ring
        · rw [htr3, mul_zero]
      rw [hd, sub_zero]; simp only [quadForm, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have hd2 : (∑ i : Fin 3, ∑ j : Fin 3, D i j ^ 2) = 6 * ‖p‖ ^ 4 := by
      simp only [D, sum_univ_three, ↓reduceIte, reduceEq,
        show ‖p‖ ^ 4 = (‖p‖ ^ 2) ^ 2 by ring, v3_nsq]; ring
    rw [hsp, hcr, hd2]
  have hqf : quadForm Q p = quadForm Qc p + 2 * ‖p‖ ^ 4 := by
    simp only [quadForm, hshift, mul_add, add_mul, sum_add_distrib]; congr 1
    simp only [sum_univ_three, ↓reduceIte, reduceEq,
      show ‖p‖ ^ 4 = (‖p‖ ^ 2) ^ 2 by ring, v3_nsq]; ring
  have hcoeff : quadrupoleDipoleCoeff rho c =
      -(3 / 80 : ℝ) * frobNormSq Q + (3 / 8 : ℝ) * quadForm Q p - (21 / 40 : ℝ) * ‖p‖ ^ 4 := by
    dsimp only [quadrupoleDipoleCoeff, Qc, p]; linarith
  have hgg : ‖p‖ ≤ R' := by
    have h1 : ‖totalMass rho • p‖ ≤ totalMass rho * R' := by
      rw [← heh]; refine (norm_integral_le_integral_norm _).trans ?_
      have h2 : (∫ x : Vec3, ‖rho x • (x - c)‖) ≤ ∫ x : Vec3, R' * rho x := by
        refine integral_mono_of_nonneg
          (of_forall fun _ => norm_nonneg _) (cmI hint R')
          (of_forall fun x => ?_)
        dsimp only
        by_cases hx : ‖x - c‖ ≤ R
        · rw [norm_smul, norm_eq_abs, abs_of_nonneg (hnn x)]
          exact (mll (hx.trans (le_max_left R 0)) (hnn x)).trans_eq (mul_comm _ _)
        · simp only [hsupp x (lt_of_not_ge hx), zero_smul, norm_zero, mul_zero, le_rfl]
      exact h2.trans_eq (by rw [icm, totalMass, mul_comm])
    rw [norm_smul, norm_eq_abs, abs_of_pos hm] at h1; exact le_of_mul_le_mul_left h1 hm
  have hbF : frobNormSq Q ≤ 6 * R' ^ 4 := by
    have hcs : frobNormSq Q = (totalMass rho)⁻¹ *
        ∫ x : Vec3, rho x * (∑ i : Fin 3, ∑ j : Fin 3, Q i j *
          (3 * (x - c) i * (x - c) j - if i = j then ‖x - c‖ ^ 2 else 0)) := by
      have hpull : frobNormSq Q = (totalMass rho)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3,
          Q i j * ∫ x : Vec3, rho x *
            (3 * (x - c) i * (x - c) j - if i = j then ‖x - c‖ ^ 2 else 0) := by
        simp only [frobNormSq, mul_sum]; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [sq]; dsimp only [Q, quadrupoleTensor]; ring
      rw [hpull]; congr 1
      have hsum : ∀ i : Fin 3, (∑ j : Fin 3, Q i j * ∫ x : Vec3, rho x *
            (3 * (x - c) i * (x - c) j - if i = j then ‖x - c‖ ^ 2 else 0)) =
          ∫ x : Vec3, ∑ j : Fin 3, Q i j * (rho x *
            (3 * (x - c) i * (x - c) j - if i = j then ‖x - c‖ ^ 2 else 0)) := fun i => by
        rw [isF3 fun j => cmI (hintQ i j) _]; exact sum_congr rfl fun j _ => (icm _ _).symm
      rw [sum_univ_three, hsum 0, hsum 1, hsum 2]
      have hsi (i : Fin 3) : Integrable (fun x : Vec3 => ∑ j : Fin 3,
          Q i j * (rho x * (3 * (x - c) i * (x - c) j - if i = j then ‖x - c‖ ^ 2 else 0))) :=
        igF3 fun j => cmI (hintQ i j) _
      rw [← iaddR (hsi 0) (hsi 1), ← iaddR (addI (hsi 0) (hsi 1)) (hsi 2)]
      refine congr_arg _ (funext fun x => ?_)
      simp only [sum_univ_three]; ring
    have htrQ3 : Q 0 0 + Q 1 1 + Q 2 2 = 0 := by simpa only [sum_univ_three] using htrQ
    have hgv : ∀ x : Vec3, rho x * (∑ i : Fin 3, ∑ j : Fin 3, Q i j *
          (3 * (x - c) i * (x - c) j - if i = j then ‖x - c‖ ^ 2 else 0)) ≤
        (sqrt (6 * frobNormSq Q) * R' ^ 2) * rho x := by
      intro x
      by_cases hx : ‖x - c‖ ≤ R
      · have hzx : ‖x - c‖ ≤ R' := hx.trans (le_max_left R 0)
        have hid : (∑ i : Fin 3, ∑ j : Fin 3, Q i j *
            (3 * (x - c) i * (x - c) j - if i = j then ‖x - c‖ ^ 2 else 0)) =
            3 * quadForm Q (x - c) := by
          simp_rw [mul_sub, sum_sub_distrib]
          have hd : (∑ i : Fin 3, ∑ j : Fin 3, Q i j * if i = j then ‖x - c‖ ^ 2 else 0) = 0 := by
            simp only [sum_univ_three, ↓reduceIte, reduceEq]
            trans ‖x - c‖ ^ 2 * (Q 0 0 + Q 1 1 + Q 2 2)
            · ring
            · rw [htrQ3, mul_zero]
          rw [hd, sub_zero]; simp only [quadForm, mul_sum]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
        have hsq : (3 * quadForm Q (x - c)) ^ 2 ≤ (sqrt (6 * frobNormSq Q) * R' ^ 2) ^ 2 := by
          have h1 := qf_sq_le Q htrQ (x - c)
          have hnnQ : 0 ≤ frobNormSq Q := sum_nonneg fun i _ => sum_nonneg fun j _ => s0n _
          have h6nn : (0 : ℝ) ≤ 6 * frobNormSq Q := mnn (by norm_num) hnnQ
          rw [mul_pow, mul_pow, sq_sqrt h6nn, show (R' ^ 2) ^ 2 = R' ^ 4 by ring]
          linarith [mll (pl0 (norm_nonneg _) hzx 4) h6nn]
        have hub : 3 * quadForm Q (x - c) ≤ sqrt (6 * frobNormSq Q) * R' ^ 2 :=
          le_of_sq_le_sq hsq (by positivity)
        rw [hid, mul_comm]; exact mlr hub (hnn x)
      · simp only [hsupp x (lt_of_not_ge hx), zero_mul, mul_zero, le_rfl]
    have hiLh : Integrable (fun x : Vec3 => rho x * (∑ i : Fin 3, ∑ j : Fin 3, Q i j *
          (3 * (x - c) i * (x - c) j - if i = j then ‖x - c‖ ^ 2 else 0))) := by
      simp_rw [mul_sum]
      refine igF3 fun i => igF3 fun j => ?_
      exact (cmI (hintQ i j) (Q i j)).congr (of_forall fun x => by
        dsimp only; ring)
    have hle : frobNormSq Q ≤ sqrt (6 * frobNormSq Q) * R' ^ 2 := by
      refine hcs.trans_le ?_
      have hmono := integral_mono hiLh (cmI hint (sqrt (6 * frobNormSq Q) * R' ^ 2)) hgv
      refine (mll hmono (inv_nonneg.mpr hm.le)).trans_eq ?_
      rw [icm]; change (totalMass rho)⁻¹ * (_ * totalMass rho) = _
      rw [← mul_assoc, mul_comm (totalMass rho)⁻¹, mul_assoc, ic0 hdk, mul_one]
    have hnnQ : 0 ≤ frobNormSq Q := sum_nonneg fun i _ => sum_nonneg fun j _ => s0n _
    have hsq := pl0 hnnQ hle 2
    rw [mul_pow, sq_sqrt (by positivity), show (R' ^ 2) ^ 2 = R' ^ 4 by ring] at hsq
    by_cases hQ0 : frobNormSq Q = 0
    · rw [hQ0]; positivity
    · exact le_of_mul_le_mul_left (by linarith) (lt_of_le_of_ne hnnQ (Ne.symm hQ0))
  have hbQ : |quadrupoleDipoleCoeff rho c| ≤ (3 / 2 : ℝ) * R' ^ 4 := by
    have hp4 : ‖p‖ ^ 4 ≤ R' ^ 4 := pl0 (norm_nonneg p) hgg 4
    have hnnQ : 0 ≤ frobNormSq Q := sum_nonneg fun i _ => sum_nonneg fun j _ => s0n _
    have hqp2 : quadForm Q p ^ 2 ≤ (2 * R' ^ 4) ^ 2 := by
      calc quadForm Q p ^ 2 ≤ (2 / 3 : ℝ) * frobNormSq Q * ‖p‖ ^ 4 :=
            qf_sq_le Q htrQ p
        _ ≤ (2 / 3 : ℝ) * (6 * R' ^ 4) * R' ^ 4 := by
            have h1 : frobNormSq Q * ‖p‖ ^ 4 ≤ (6 * R' ^ 4) * R' ^ 4 :=
              mul_le_mul hbF hp4 (by positivity) (by positivity)
            linarith
        _ = (2 * R' ^ 4) ^ 2 := by ring
    have hqp : |quadForm Q p| ≤ 2 * R' ^ 4 := by
      rw [← sq_abs] at hqp2; exact le_of_sq_le_sq hqp2 (by positivity)
    rw [hcoeff, abs_le]; constructor <;> linarith [abs_le.mp hqp, pnn hR' 4, pnn (norm_nonneg p) 4]
  exact ⟨hshift, hfrob, hqf, hcoeff, hgg, hbF, hbQ⟩
private lemma bMult_12 {rho : Vec3 → ℝ} {c e : Vec3} {R : ℝ}
    (hint : Integrable rho) (hnn : ∀ x, 0 ≤ rho x)
    (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0) (hm : 0 < totalMass rho)
    (he : ‖e‖ = 1) (g : SO3) :
    let u := rotVec g⁻¹ e; let p := centerOfMass rho - c; let Q := quadrupoleTensor rho c
    let K1 := bMl kr1 rho c e g; let K2 := bMl kr2 rho c e g; let a1 := inner ℝ K1 e
    let a2 := inner ℝ K2 e; let b1 := K1 - a1 • e; let b2 := K2 - a2 • e
    K1 = (-3 * inner ℝ p u) • e + rotVec g p ∧
    a1 = -2 * inner ℝ p u ∧
    b1 = rotVec g p - (inner ℝ p u) • e ∧
    ‖b1‖ ^ 2 = ‖p‖ ^ 2 - (inner ℝ p u) ^ 2 ∧
    K2 = ((5 / 2 : ℝ) * quadForm Q u) • e - rotVec g (mVc Q u) ∧
    a2 = (3 / 2 : ℝ) * quadForm Q u ∧
    ‖b2‖ ^ 2 = ‖mVc Q u‖ ^ 2 - quadForm Q u ^ 2 ∧
    inner ℝ b1 b2 = inner ℝ p u * quadForm Q u - inner ℝ p (mVc Q u) := by
  intro u p Q K1 K2 a1 a2 b1 b2; have hdk : totalMass rho ≠ 0 := hm.ne'
  let R' : ℝ := max R 0
  have hiPs : Integrable (fun y : Vec3 => rho y • (y - c)) := by
    refine Integrable.mono' (cmI hint.norm R')
      (hint.aestronglyMeasurable.smul (continuous_id.sub continuous_const).aestronglyMeasurable)
      (of_forall fun y => ?_)
    by_cases hy : ‖y - c‖ ≤ R
    · rw [norm_smul, mul_comm]; exact mlr (hy.trans (le_max_left R 0)) (norm_nonneg _)
    · rw [hsupp y (lt_of_not_ge hy), zero_smul, norm_zero, norm_zero, mul_zero]
  have haV : Integrable (fun y : Vec3 => rho y • y) :=
    (hiPs.add (smcV hint c)).congr (of_forall fun y => by
      simp only [Pi.add_apply, smul_sub, sub_add_cancel])
  have hgE : (totalMass rho)⁻¹ • (∫ y : Vec3, rho y • (y - c)) = p := by
    simp only [smul_sub]
    rw [isubV haV (smcV hint c), iscV, ← totalMass, smul_sub, smul_smul, ic0 hdk, one_smul]; rfl
  have hfw : Integrable (fun y : Vec3 => rho y • rotVec g (y - c)) :=
    ((rotLIE g).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hiPs).congr
      (of_forall fun y => by
        change rotVec g (rho y • (y - c)) = _; rw [rot_smul])
  have hgp : (totalMass rho)⁻¹ • (∫ y : Vec3, rho y • rotVec g (y - c)) = rotVec g p := by
    have hclm := (rotLIE g).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hiPs
    have h1 : (∫ y : Vec3, rho y • rotVec g (y - c)) = rotVec g (∫ y : Vec3, rho y • (y - c)) := by
      exact (congr_arg _ (funext fun y => (rot_smul g (rho y) (y - c)).symm)).trans hclm
    rw [h1, ← rot_smul, hgE]
  have hfq : Integrable (fun y : Vec3 => rho y * inner ℝ (y - c) u) :=
    ((innerSL ℝ u).integrable_comp hiPs).congr (of_forall fun y => by
      simp only [innerSL_apply_apply, isr, icV u])
  have hfN : (totalMass rho)⁻¹ * (∫ y : Vec3, rho y * inner ℝ (y - c) u) = inner ℝ p u := by
    have hclm := (innerSL ℝ u).integral_comp_comm hiPs
    have h1 : (∫ y : Vec3, rho y * inner ℝ (y - c) u) =
        inner ℝ (∫ y : Vec3, rho y • (y - c)) u := by
      simpa only [comp_def, innerSL_apply_apply, isr, icV u] using hclm
    rw [h1, ← isl, hgE]
  have hK1 : K1 = (-3 * inner ℝ p u) • e + rotVec g p := by
    simp only [K1, bMl, kr1, rot_adj g _ e, smul_add, smul_smul]
    have h1 : Integrable (fun y : Vec3 => (rho y * (-3 * inner ℝ (y - c) u)) • e) :=
      ((cmI hfq (-3)).congr (of_forall fun y => by
        dsimp only; ring)).smul_const e
    rw [iaddV h1 hfw, smul_add, iscV, smul_smul, hgp]; congr 2
    rw [show (fun y : Vec3 => rho y * (-3 * inner ℝ (y - c) u)) =
      fun y => (-3 : ℝ) * (rho y * inner ℝ (y - c) u) from funext fun y => by ring,
      icm, ← hfN]; ring
  have ha1 : a1 = -2 * inner ℝ p u := by
    simp only [a1, hK1, ial, isl, isn, he, rot_adj g p e, u]; ring
  have hb1 : b1 = rotVec g p - (inner ℝ p u) • e := by
    simp only [b1, hK1, ha1]; ext i; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have hgz : ‖b1‖ ^ 2 = ‖p‖ ^ 2 - (inner ℝ p u) ^ 2 := by
    rw [hb1, norm_sub_sq_real, rNm, norm_smul, norm_eq_abs, he, mul_one,
      isr, rot_adj g p e, sq_abs]; ring
  obtain ⟨hintQ, _, _⟩ := quad_stb hint hnn hsupp c
  let qvec : Vec3 → Vec3 := fun y => (3 * inner ℝ (y - c) u) • (y - c) - ‖y - c‖ ^ 2 • u
  have hba : ∀ (y : Vec3) (i : Fin 3), rho y * qvec y i = ∑ j : Fin 3,
      u j * (rho y * (3 * (y - c) i * (y - c) j - if i = j then ‖y - c‖ ^ 2 else 0)) := by
    intro y i; simp only [qvec, sub_apply, smul_apply, smul_eq_mul, v3_inn, sum_univ_three]
    fin_cases i <;> simp only [isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      reduceEq, ↓reduceIte] <;> ring
  have hdA : ∀ i : Fin 3, Integrable (fun y : Vec3 => rho y * qvec y i) :=
    fun i => (igF3 fun j => cmI (hintQ i j) (u j)).congr
      (of_forall fun y => (hba y i).symm)
  have hax : Integrable (fun y : Vec3 => rho y • qvec y) := by
    have hsum := integrable_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
      smcV (hdA i) (eBs i)
    refine hsum.congr (of_forall fun y => ?_)
    ext j; simp only [sum_univ_three, add_apply, smul_apply, smul_eq_mul, eBs, single, single_apply]
    fin_cases j <;> simp only [isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  have hbW : (totalMass rho)⁻¹ • (∫ y : Vec3, rho y • qvec y) = mVc Q u := by
    ext i; rw [smul_apply, smul_eq_mul, mv_app]
    have h1 : (∫ y : Vec3, rho y • qvec y) i = ∫ y : Vec3, rho y * qvec y i :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Vec3 →L[ℝ] ℝ).integral_comp_comm hax).symm
    rw [h1, show (fun y : Vec3 => rho y * qvec y i) = _ from funext fun y => hba y i,
      isF3 fun j => cmI (hintQ i j) (u j), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [icm]; simp only [Q, quadrupoleTensor]; ring
  have hgu : rotVec g u = e := rot_invR g e
  have heE : ‖u‖ = 1 := by simp only [u, rNm, he]
  have hdg : ∀ y : Vec3, rho y • kr2 e (rotVec g (y - c)) =
      ((5 / 2 : ℝ) * inner ℝ u (rho y • qvec y)) • e - rotVec g (rho y • qvec y) := by
    intro y
    have hsc : inner ℝ u (qvec y) = 3 * (inner ℝ (y - c) u) ^ 2 - ‖y - c‖ ^ 2 := by
      simp only [qvec, isR, isr, isn, heE, icV u (y - c)]; ring
    rw [isr, hsc]; rw [kr2, rot_adj g (y - c) e, rNm]
    simp only [qvec, rot_smul, rot_sub, hgu, u]
    ext i; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have hK2 : K2 = ((5 / 2 : ℝ) * quadForm Q u) • e - rotVec g (mVc Q u) := by
    simp only [K2, bMl]
    rw [show (fun y : Vec3 => rho y • kr2 e (rotVec g (y - c))) = _ from funext hdg]
    have hht : Integrable (fun y : Vec3 => (5 / 2 : ℝ) * inner ℝ u (rho y • qvec y)) :=
      ((innerSL ℝ u).integrable_comp hax).const_mul (5 / 2)
    have hi_g : Integrable (fun y : Vec3 => rotVec g (rho y • qvec y)) :=
      (rotLIE g).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hax
    rw [isubV (smcV hht e) hi_g, smul_sub, iscV, icm, smul_smul]
    have hclm1 : (∫ y : Vec3, inner ℝ u (rho y • qvec y)) =
        inner ℝ u (∫ y : Vec3, rho y • qvec y) :=
      (innerSL ℝ u).integral_comp_comm hax
    have hclm2 : (∫ y : Vec3, rotVec g (rho y • qvec y)) = rotVec g (∫ y : Vec3, rho y • qvec y) :=
      (rotLIE g).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hax
    rw [hclm1, hclm2, ← rot_smul, hbW,
      show (totalMass rho)⁻¹ * (5 / 2 * inner ℝ u (∫ y : Vec3, rho y • qvec y)) =
        (5 / 2) * inner ℝ u ((totalMass rho)⁻¹ • ∫ y : Vec3, rho y • qvec y) by
        rw [isr]; ring, hbW, inn_mv]
  have hcc : inner ℝ (rotVec g (mVc Q u)) e = quadForm Q u := by rw [rot_adj, icV, inn_mv]
  have ha2 : a2 = (3 / 2 : ℝ) * quadForm Q u := by
    simp only [a2, hK2, isL, isl, isn, he, hcc]; ring
  have hb2 : b2 = quadForm Q u • e - rotVec g (mVc Q u) := by
    simp only [b2, hK2, ha2]; ext i; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
  have hfL : ‖b2‖ ^ 2 = ‖mVc Q u‖ ^ 2 - quadForm Q u ^ 2 := by
    rw [hb2, norm_sub_sq_real, norm_smul, norm_eq_abs, he, mul_one, rNm,
      isl, icV (rotVec g (mVc Q u)) e, hcc, sq_abs]; ring
  have hb12 : inner ℝ b1 b2 = inner ℝ p u * quadForm Q u - inner ℝ p (mVc Q u) := by
    simp only [hb1, hb2, isL, isR, isl, isr, isn, he, rot_inn g p (mVc Q u),
      rot_adj g p e, icV (rotVec g (mVc Q u)) e, hcc, u]; ring
  exact ⟨hK1, ha1, hb1, hgz, hK2, ha2, hfL, hb12⟩
private lemma sIv [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    (e : Vec3) {F : Vec3 → ℝ} (hF : Continuous F) :
    (∫ g : SO3, F (rotVec g⁻¹ e) ∂mu) = ∫ g : SO3, F (rotVec g e) ∂mu := by
  have h1 := integral_map (measurable_inv.aemeasurable (μ := mu))
    (hF.comp (cRL e)).aestronglyMeasurable
  rw [so3_invM mu] at h1; exact h1.symm
private lemma so3_integral_odd_rotVec [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    {e : Vec3} (he : ‖e‖ = 1) {F : Vec3 → ℝ} (hF : Continuous F)
    (hodd : ∀ u : Vec3, F (-u) = -F u) :
    (∫ g : SO3, F (rotVec g⁻¹ e) ∂mu) = 0 := by
  rw [sIv mu e hF]
  obtain ⟨h, hh⟩ := so3_sph e (-e) he (by rw [norm_neg, he])
  have hmr := integral_map ((measurable_mul_const h).aemeasurable (μ := mu))
    (hF.comp (cRL e)).aestronglyMeasurable
  rw [so3_mulR mu h] at hmr
  have hneg : (∫ g : SO3, F (rotVec g e) ∂mu) = -∫ g : SO3, F (rotVec g e) ∂mu :=
    hmr.trans ((congr_arg _ (funext fun g => by
      dsimp only [comp_def]; rw [rot_mul, hh, rot_neg, hodd])).trans (integral_neg _))
  linarith
private lemma so3_qint [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    {e : Vec3} (he : ‖e‖ = 1) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hsym : ∀ i j : Fin 3, Q i j = Q j i) (htr : ∑ i : Fin 3, Q i i = 0) (p : Vec3) :
    (∫ g : SO3, quadForm Q (rotVec g⁻¹ e) ∂mu) = 0 ∧
    (∫ g : SO3, ‖mVc Q (rotVec g⁻¹ e)‖ ^ 2 ∂mu) = (1 / 3 : ℝ) * frobNormSq Q ∧
    (∫ g : SO3, quadForm Q (rotVec g⁻¹ e) ^ 2 ∂mu) = (2 / 15 : ℝ) * frobNormSq Q ∧
    (∫ g : SO3, inner ℝ p (rotVec g⁻¹ e) *
        inner ℝ p (mVc Q (rotVec g⁻¹ e)) ∂mu) = (1 / 3 : ℝ) * quadForm Q p ∧
    (∫ g : SO3, (inner ℝ p (rotVec g⁻¹ e)) ^ 2 * quadForm Q (rotVec g⁻¹ e) ∂mu) =
        (2 / 15 : ℝ) * quadForm Q p ∧
    (∫ g : SO3, (inner ℝ p (rotVec g⁻¹ e)) ^ 2 ∂mu) = (1 / 3 : ℝ) * ‖p‖ ^ 2 ∧
    (∫ g : SO3, (inner ℝ p (rotVec g⁻¹ e)) ^ 4 ∂mu) = (1 / 5 : ℝ) * ‖p‖ ^ 4 := by
  have hci : ∀ i : Fin 3, Continuous (fun u : Vec3 => u i) :=
    fun i => cAp i
  have heR : Continuous (quadForm Q) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hci i).mul continuous_const).mul (hci j)
  have hfO : Continuous (mVc Q) := (toEuclideanLin Q).toContinuousLinearMap.continuous
  have hcoord : ∀ (u : Vec3) (i : Fin 3), u i = inner ℝ u (eBs i) := fun u i => by
    rw [v3_inn]; fin_cases i <;> simp [eBs, single]
  have haX : ∀ i j : Fin 3, inner ℝ (eBs i) (eBs j) = if i = j then 1 else 0 := by
    intro i j; rw [← hcoord (eBs i) j]; simp only [eBs, single, single_apply, eq_comm]
  have hm2 : ∀ i j : Fin 3, (∫ g : SO3, rotVec g e i * rotVec g e j ∂mu) =
      (1 / 3 : ℝ) * (if i = j then 1 else 0) := fun i j => by
    simp_rw [hcoord _ i, hcoord _ j]
    rw [so3_mom mu e (eBs i) (eBs j), he, one_pow, mul_one, haX]
  have hm4 : ∀ i j k l : Fin 3,
      (∫ g : SO3, rotVec g e i * rotVec g e j * rotVec g e k * rotVec g e l ∂mu) =
      (1 / 15 : ℝ) * ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
        (if i = k then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) := fun i j k l => by
    simp_rw [hcoord _ i, hcoord _ j, hcoord _ k, hcoord _ l]
    rw [sM4 mu e (eBs i) (eBs j) (eBs k) (eBs l), he, one_pow, haX, haX, haX, haX, haX, haX]
  have hcg : ∀ i : Fin 3, Continuous (fun g : SO3 => rotVec g e i) :=
    fun i => (hci i).comp (cRL e)
  have hint2 : ∀ i j : Fin 3,
      Integrable (fun g : SO3 => rotVec g e i * rotVec g e j) mu := fun i j =>
    iSO3 (cMul (hcg i) (hcg j))
  have hint4 : ∀ i j k l : Fin 3, Integrable
      (fun g : SO3 => rotVec g e i * rotVec g e j * rotVec g e k * rotVec g e l) mu :=
    fun i j k l => (cMul (cMul (cMul (hcg i) (hcg j)) (hcg k))
      (hcg l)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have htr3 : Q 0 0 + Q 1 1 + Q 2 2 = 0 := by simpa only [sum_univ_three] using htr
  have hs01 := hsym 0 1; have hs02 := hsym 0 2; have hs12 := hsym 1 2
  have h1 : (∫ g : SO3, quadForm Q (rotVec g⁻¹ e) ∂mu) = 0 := by
    rw [sIv mu e heR]; simp only [quadForm]
    have hint2q : ∀ i j : Fin 3, Integrable
        (fun g : SO3 => rotVec g e i * Q i j * rotVec g e j) mu := fun i j =>
      (cmI (hint2 i j) (Q i j)).congr (of_forall fun g => by
        dsimp only; ring)
    rw [isF3 fun i => igF3 fun j => hint2q i j]
    have hstep : ∀ i : Fin 3, (∫ g : SO3, ∑ j : Fin 3, rotVec g e i * Q i j * rotVec g e j ∂mu) =
        ∑ j : Fin 3, Q i j * ((1 / 3 : ℝ) * if i = j then 1 else 0) := fun i => by
      rw [isF3 fun j => hint2q i j]; refine sum_congr rfl fun j _ => ?_
      rw [show (fun g : SO3 => rotVec g e i * Q i j * rotVec g e j) =
        fun g => Q i j * (rotVec g e i * rotVec g e j) from funext fun g => by ring,
        icm, hm2]
    rw [sum_univ_three, hstep 0, hstep 1, hstep 2]
    simp only [sum_univ_three, isValue, reduceEq, ↓reduceIte]; linarith
  have h2 : (∫ g : SO3, ‖mVc Q (rotVec g⁻¹ e)‖ ^ 2 ∂mu) = (1 / 3 : ℝ) * frobNormSq Q := by
    rw [sIv mu e (F := fun u => ‖mVc Q u‖ ^ 2) (hfO.norm.pow 2)]
    have hexp : (fun g : SO3 => ‖mVc Q (rotVec g e)‖ ^ 2) = fun g =>
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (Q i j * Q i k) * (rotVec g e j * rotVec g e k) := by
      funext g; rw [EuclideanSpace.norm_eq, sq_sqrt (sum_nonneg fun _ _ => s0n _)]
      refine sum_congr rfl fun i _ => ?_
      rw [norm_eq_abs, sq_abs, mv_app, sq, sum_mul]; exact sum_congr rfl fun j _ => by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [hexp, isF3 fun i => igF3 fun j =>
        igF3 fun k => cmI (hint2 j k) _]
    have hstep : ∀ i : Fin 3, (∫ g : SO3, ∑ j : Fin 3, ∑ k : Fin 3,
          (Q i j * Q i k) * (rotVec g e j * rotVec g e k) ∂mu) =
        ∑ j : Fin 3, ∑ k : Fin 3, (Q i j * Q i k) * ((1 / 3 : ℝ) * if j = k then 1 else 0) :=
      fun i => by
        rw [isF3 fun j =>
          igF3 fun k => cmI (hint2 j k) _]
        refine sum_congr rfl fun j _ => ?_
        rw [isF3 fun k => cmI (hint2 j k) _]; exact sum_congr rfl fun k _ => by rw [icm, hm2]
    simp_rw [hstep, ← mul_assoc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
    simp only [frobNormSq, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h3 : (∫ g : SO3, quadForm Q (rotVec g⁻¹ e) ^ 2 ∂mu) = (2 / 15 : ℝ) * frobNormSq Q := by
    rw [sIv mu e (F := fun u => quadForm Q u ^ 2) (heR.pow 2)]
    have hexp : (fun g : SO3 => quadForm Q (rotVec g e) ^ 2) = fun g =>
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          (Q i j * Q k l) * (rotVec g e i * rotVec g e j * rotVec g e k * rotVec g e l) := by
      funext g; simp only [quadForm, sq, sum_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    rw [hexp]
    have hstep : (∫ g : SO3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (Q i j * Q k l) * (rotVec g e i * rotVec g e j * rotVec g e k * rotVec g e l) ∂mu) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (Q i j * Q k l) *
          ((1 / 15 : ℝ) * ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
            (if i = k then 1 else 0) * (if j = l then 1 else 0) +
            (if i = l then 1 else 0) * (if j = k then 1 else 0))) := by
      rw [isF3 fun i => igF3 fun j =>
          igF3 fun k =>
            igF3 fun l => cmI (hint4 i j k l) _]
      refine sum_congr rfl fun i _ => ?_
      rw [isF3 fun j => igF3 fun k =>
          igF3 fun l => cmI (hint4 i j k l) _]
      refine sum_congr rfl fun j _ => ?_
      rw [isF3 fun k =>
        igF3 fun l => cmI (hint4 i j k l) _]
      refine sum_congr rfl fun k _ => ?_
      rw [isF3 fun l => cmI (hint4 i j k l) _]; exact sum_congr rfl fun l _ => by rw [icm, hm4]
    rw [hstep]
    have halg : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (Q i j * Q k l) *
        ((1 / 15 : ℝ) * ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
          (if i = k then 1 else 0) * (if j = l then 1 else 0) +
          (if i = l then 1 else 0) * (if j = k then 1 else 0)))) =
        (1 / 15 : ℝ) * ((Q 0 0 + Q 1 1 + Q 2 2) * (∑ k : Fin 3, Q k k) +
          ∑ i : Fin 3, ∑ j : Fin 3, (Q i j ^ 2 + Q i j * Q j i)) := by
      have h1 (i j : Fin 3) : (∑ k : Fin 3, ∑ l : Fin 3, Q i j * Q k l *
          ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
            (if i = k then 1 else 0) * (if j = l then 1 else 0) +
            (if i = l then 1 else 0) * (if j = k then 1 else 0))) =
          (if i = j then Q i j * ∑ k : Fin 3, Q k k else 0) + (Q i j ^ 2 + Q i j * Q j i) := by
        simp_rw [mul_add, sum_add_distrib, add_assoc]
        refine congr_arg₂ (· + ·) ?_ (congr_arg₂ (· + ·) ?_ ?_)
        · by_cases h : i = j
          · simp_rw [if_pos h, one_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
              mem_univ, if_true]; exact (mul_sum _ _ _).symm
          · simp_rw [if_neg h, zero_mul, mul_zero, sum_const_zero]
        · simp_rw [← mul_assoc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ,
            if_true, Finset.sum_ite_eq, mem_univ, if_true, sq]
        · rw [Finset.sum_comm]; simp_rw [← mul_assoc, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, mem_univ, if_true, Finset.sum_ite_eq, mem_univ, if_true]
      simp_rw [mul_left_comm _ (1 / 15 : ℝ), ← mul_sum, h1, sum_add_distrib]
      congr 2; simp_rw [Finset.sum_ite_eq, mem_univ, if_true, ← sum_mul, sum_univ_three]
    rw [halg, htr3, zero_mul, zero_add]; simp only [frobNormSq, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hsym j i]; ring
  have hfh : inner ℝ p (mVc Q p) = quadForm Q p := inn_mv Q p
  have hex : ∀ u : Vec3, inner ℝ p (mVc Q u) = inner ℝ u (mVc Q p) := by
    intro u; simp only [inn_mvec, sum_univ_three, hs01, hs02, hs12]; ring
  have h4 : (∫ g : SO3, inner ℝ p (rotVec g⁻¹ e) *
      inner ℝ p (mVc Q (rotVec g⁻¹ e)) ∂mu) = (1 / 3 : ℝ) * quadForm Q p := by
    rw [sIv mu e (F := fun u => inner ℝ p u * inner ℝ p (mVc Q u))
      ((continuous_const.inner continuous_id).mul (continuous_const.inner hfO))]
    have hfn : (fun g : SO3 => inner ℝ p (rotVec g e) *
        inner ℝ p (mVc Q (rotVec g e))) = fun g =>
        inner ℝ (rotVec g e) p * inner ℝ (rotVec g e) (mVc Q p) :=
      funext fun g => by rw [hex, icV p]
    rw [hfn]; rw [so3_mom mu e p (mVc Q p), he, one_pow, mul_one, hfh]
  have h5 : (∫ g : SO3, (inner ℝ p (rotVec g⁻¹ e)) ^ 2 * quadForm Q (rotVec g⁻¹ e) ∂mu) =
      (2 / 15 : ℝ) * quadForm Q p := by
    rw [sIv mu e (F := fun u => (inner ℝ p u) ^ 2 * quadForm Q u)
      (((continuous_const.inner continuous_id).pow 2).mul heR)]
    have hexp : (fun g : SO3 => (inner ℝ p (rotVec g e)) ^ 2 * quadForm Q (rotVec g e)) =
        fun g => ∑ i : Fin 3, ∑ j : Fin 3,
          Q i j * (inner ℝ (rotVec g e) p * inner ℝ (rotVec g e) p * inner ℝ (rotVec g e) (eBs i) *
            inner ℝ (rotVec g e) (eBs j)) := by
      funext g; simp only [quadForm, mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hcoord _ i, hcoord _ j, icV p]; ring
    have hdH : ∀ i j : Fin 3, Integrable (fun g : SO3 =>
        inner ℝ (rotVec g e) p * inner ℝ (rotVec g e) p * inner ℝ (rotVec g e) (eBs i) *
          inner ℝ (rotVec g e) (eBs j)) mu := fun i j =>
      (((((cRL e).inner continuous_const).mul ((cRL e).inner continuous_const)).mul
        ((cRL e).inner continuous_const)).mul
        ((cRL e).inner continuous_const)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hep (i j : Fin 3) : Integrable (fun g : SO3 =>
        Q i j * (inner ℝ (rotVec g e) p * inner ℝ (rotVec g e) p * inner ℝ (rotVec g e) (eBs i) *
          inner ℝ (rotVec g e) (eBs j))) mu := cmI (hdH i j) (Q i j)
    rw [hexp, isF3 fun i => igF3 fun j => hep i j]
    have hstep : ∀ i : Fin 3, (∫ g : SO3, ∑ j : Fin 3, Q i j *
        (inner ℝ (rotVec g e) p * inner ℝ (rotVec g e) p * inner ℝ (rotVec g e) (eBs i) *
          inner ℝ (rotVec g e) (eBs j)) ∂mu) =
        ∑ j : Fin 3, Q i j * ((1 / 15 : ℝ) *
          (‖p‖ ^ 2 * (if i = j then 1 else 0) + 2 * (p i * p j))) := fun i => by
      rw [isF3 fun j => hep i j]; refine sum_congr rfl fun j _ => ?_
      have hm4p := sM4 mu e p p (eBs i) (eBs j)
      rw [he, one_pow, isn, haX, ← hcoord p i, ← hcoord p j] at hm4p
      change (∫ g : SO3, Q i j * _ ∂mu) = _; rw [icm, hm4p]; ring
    simp_rw [hstep, mul_left_comm _ (1 / 15 : ℝ), ← mul_sum, mul_add, sum_add_distrib]
    have hd : (∑ i : Fin 3, ∑ j : Fin 3,
        Q i j * (‖p‖ ^ 2 * if i = j then 1 else 0)) = 0 := by
      simp_rw [← mul_assoc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, if_true,
        ← sum_mul, htr, zero_mul]
    rw [hd, zero_add]
    simp only [quadForm, mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h6 : (∫ g : SO3, (inner ℝ p (rotVec g⁻¹ e)) ^ 2 ∂mu) = (1 / 3 : ℝ) * ‖p‖ ^ 2 := by
    rw [sIv mu e (F := fun u => (inner ℝ p u) ^ 2)
      ((continuous_const.inner continuous_id).pow 2)]
    simp_rw [icV (rotVec _ e) p]
    rw [sPw mu e p 2 (bL rfl)]
    simp only [even_two, ↓reduceIte, he, one_mul]; norm_num; ring
  have h7 : (∫ g : SO3, (inner ℝ p (rotVec g⁻¹ e)) ^ 4 ∂mu) = (1 / 5 : ℝ) * ‖p‖ ^ 4 := by
    rw [sIv mu e (F := fun u => (inner ℝ p u) ^ 4)
      ((continuous_const.inner continuous_id).pow 4)]
    simp_rw [icV (rotVec _ e) p]
    rw [sPw mu e p 4 (bL rfl)]
    simp only [show Even (4 : ℕ) from ⟨2, rfl⟩, ↓reduceIte, he, one_mul]; norm_num; ring
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
private lemma so3_hex0 [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    {rho : Vec3 → ℝ} {c e : Vec3} {R : ℝ}
    (hint : Integrable rho) (hnn : ∀ x, 0 ≤ rho x)
    (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0) (hm : 0 < totalMass rho)
    (hR : 0 ≤ R) (he : ‖e‖ = 1) :
    let K1 := bMl kr1 rho c e; let K3 := bMl kr3 rho c e; let K4 := bMl kr4 rho c e
    (∫ g : SO3, inner ℝ (K4 g) e ∂mu) = 0 ∧
    (∫ g : SO3, ((3 / 4 : ℝ) * inner ℝ (K1 g) e * inner ℝ (K3 g) e -
        (3 / 2 : ℝ) * inner ℝ (K1 g - (inner ℝ (K1 g) e) • e)
          (K3 g - (inner ℝ (K3 g) e) • e)) ∂mu) = 0 := by
  intro K1 K3 K4; let p := centerOfMass rho - c
  obtain ⟨_, _, hc3, hc4⟩ := con_ker e; have hb := kern_nbd he
  obtain ⟨hi3, _, _⟩ := bMult_bd (e := e) (C := 34) (m := 3) (n0 34)
    hc3 (fun z => (hb z).2.2.1) hint hnn hsupp hm hR
  obtain ⟨hi4, _, _⟩ := bMult_bd (e := e) (C := 93) (m := 4) (n0 93)
    hc4 (fun z => (hb z).2.2.2) hint hnn hsupp hm hR
  have hah {F : SO3 → Vec3 → ℝ} {B : ℝ} (hB : 0 ≤ B)
      (hmeas : AEStronglyMeasurable (uncurry F) (mu.prod volume))
      (hpt : ∀ g y, ‖F g y‖ ≤ B * ‖rho y‖) :
      Integrable (uncurry F) (mu.prod volume) := by
    have hdom : Integrable (fun gy : SO3 × Vec3 => (1 : ℝ) * (B * ‖rho gy.2‖)) (mu.prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod (cmI hint.norm B)
    exact Integrable.mono' hdom hmeas (of_forall fun gy => by
        simpa only [uncurry, one_mul] using hpt gy.1 gy.2)
  have h1 : (∫ g : SO3, inner ℝ (K4 g) e ∂mu) = 0 := by
    have hcN : ∀ g : SO3, inner ℝ (K4 g) e =
        (totalMass rho)⁻¹ * ∫ y : Vec3, rho y * inner ℝ (kr4 e (rotVec g (y - c))) e := by
      intro g; simp only [K4, bMl, isl]; congr 1
      have hclm := (innerSL ℝ e).integral_comp_comm (hi4 g)
      simpa only [comp_def, innerSL_apply_apply, isr, icV e] using hclm.symm
    let F4 : SO3 → Vec3 → ℝ := fun g y => rho y * inner ℝ (kr4 e (rotVec g (y - c))) e
    have hcont4 : Continuous (fun gy : SO3 × Vec3 =>
        inner ℝ (kr4 e (rotVec gy.1 (gy.2 - c))) e) :=
      (hc4.comp (cont_rot.comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)))).inner continuous_const
    have hintF4 : Integrable (uncurry F4) (mu.prod volume) :=
      hah (B := 93 * R ^ 4) (by positivity)
        ((hint.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).mul
          hcont4.aestronglyMeasurable) (fun g y => by
          by_cases hy : ‖y - c‖ ≤ R
          · rw [norm_eq_abs, abs_mul, mul_comm, norm_eq_abs]; refine mlr ?_ (ann _)
            have hin4 : |inner ℝ (kr4 e (rotVec g (y - c))) e| ≤ ‖kr4 e (rotVec g (y - c))‖ := by
              simpa only [he, mul_one] using ain _ e
            exact hin4.trans (((hb _).2.2.2).trans (by rw [rNm]; gcongr))
          · simp only [F4, hsupp y (lt_of_not_ge hy), zero_mul, norm_zero, mul_zero, le_rfl])
    simp_rw [hcN]; rw [icm, integral_integral_swap hintF4]
    have hinner0 : ∀ y : Vec3, (∫ g : SO3, F4 g y ∂mu) = 0 := fun y => by
      let z := y - c
      have hhc : ∀ g : SO3, F4 g y = rho y * ((175 / 8 : ℝ) * (inner ℝ z (rotVec g⁻¹ e)) ^ 4 -
            (75 / 4 : ℝ) * (inner ℝ z (rotVec g⁻¹ e)) ^ 2 * ‖z‖ ^ 2 +
            (15 / 8 : ℝ) * ‖z‖ ^ 4) := fun g => by
        simp only [F4, kr4, z, ial, isl, isn, he, rot_adj g _ e, rNm]; ring
      simp_rw [hhc]
      rw [icm, sIv mu e
        (F := fun u => (175 / 8 : ℝ) * (inner ℝ z u) ^ 4 -
          (75 / 4 : ℝ) * (inner ℝ z u) ^ 2 * ‖z‖ ^ 2 + (15 / 8 : ℝ) * ‖z‖ ^ 4)
        (((((continuous_const.inner continuous_id).pow 4).const_mul _).sub
          ((((continuous_const.inner continuous_id).pow 2).const_mul _).mul continuous_const)).add
          continuous_const)]
      have hc : Continuous (fun g : SO3 => inner ℝ (rotVec g e) z) :=
        (cRL e).inner continuous_const
      have hi_4 : Integrable (fun g : SO3 => (175 / 8 : ℝ) * (inner ℝ (rotVec g e) z) ^ 4) mu :=
        (cCM (hc.pow 4) _).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hi_2 : Integrable
          (fun g : SO3 => (75 / 4 : ℝ) * (inner ℝ (rotVec g e) z) ^ 2 * ‖z‖ ^ 2) mu :=
        ((cCM (hc.pow 2) _).mul continuous_const).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      simp_rw [icV (rotVec _ e) z]
      rw [iaddR (subI hi_4 hi_2) (integrable_const _), isubR hi_4 hi_2, icm,
        imc, icm, integral_const, probReal_univ, one_smul,
        sPw mu e z 4 (bL rfl), sPw mu e z 2 (bL rfl)]
      simp only [show Even (4 : ℕ) from ⟨2, rfl⟩, even_two, ↓reduceIte, he, one_mul]; ring
    simp only [hinner0, izR, mul_zero]
  have h2 : (∫ g : SO3, ((3 / 4 : ℝ) * inner ℝ (K1 g) e * inner ℝ (K3 g) e -
      (3 / 2 : ℝ) * inner ℝ (K1 g - (inner ℝ (K1 g) e) • e)
        (K3 g - (inner ℝ (K3 g) e) • e)) ∂mu) = 0 := by
    let phi : SO3 → Vec3 → ℝ := fun g z =>
      let u := rotVec g⁻¹ e
      (105 / 4 : ℝ) * (inner ℝ p u * (inner ℝ z u) ^ 3) -
      (45 / 4 : ℝ) * (inner ℝ p u * inner ℝ z u) * ‖z‖ ^ 2 -
      (45 / 4 : ℝ) * (inner ℝ z u) ^ 2 * inner ℝ p z +
      (9 / 4 : ℝ) * (‖z‖ ^ 2 * inner ℝ p z)
    have hcN : ∀ g : SO3, (3 / 4 : ℝ) * inner ℝ (K1 g) e * inner ℝ (K3 g) e -
        (3 / 2 : ℝ) * inner ℝ (K1 g - (inner ℝ (K1 g) e) • e) (K3 g - (inner ℝ (K3 g) e) • e) =
        (totalMass rho)⁻¹ * ∫ y : Vec3, rho y * phi g (y - c) := by
      intro g; obtain ⟨_, ha1, hb1, _, _, _, _, _⟩ := bMult_12 hint hnn hsupp hm he g
      let b1g := rotVec g p - (inner ℝ p (rotVec g⁻¹ e)) • e
      have hb1e : inner ℝ b1g e = 0 := by
        simp only [b1g, isL, isl, isn, he, rot_adj g p e]; ring
      let w : Vec3 := ((3 / 4 : ℝ) * (-2 * inner ℝ p (rotVec g⁻¹ e))) • e - (3 / 2 : ℝ) • b1g
      have hlhs : (3 / 4 : ℝ) * inner ℝ (K1 g) e * inner ℝ (K3 g) e -
          (3 / 2 : ℝ) * inner ℝ (K1 g - (inner ℝ (K1 g) e) • e)
            (K3 g - (inner ℝ (K3 g) e) • e) = inner ℝ w (K3 g) := by
        dsimp only [K1]; rw [hb1, ha1]
        have hK3b : inner ℝ b1g (K3 g - (inner ℝ (K3 g) e) • e) = inner ℝ b1g (K3 g) := by
          rw [isR, isr, hb1e, mul_zero, sub_zero]
        change (3 / 4 : ℝ) * (-2 * inner ℝ p (rotVec g⁻¹ e)) * inner ℝ (K3 g) e -
          (3 / 2 : ℝ) * inner ℝ b1g (K3 g - (inner ℝ (K3 g) e) • e) = inner ℝ w (K3 g)
        rw [hK3b, icV e (K3 g)]; simp only [w, isL, isl]
      rw [hlhs]; simp only [K3, bMl, isr]; congr 1
      have hclm : (∫ y : Vec3, inner ℝ w (rho y • kr3 e (rotVec g (y - c)))) =
          inner ℝ w (∫ y : Vec3, rho y • kr3 e (rotVec g (y - c))) :=
        (innerSL ℝ w).integral_comp_comm (hi3 g)
      rw [← hclm]; refine congr_arg _ (funext fun y => ?_); rw [isr]; congr 1
      let u := rotVec g⁻¹ e; let z := y - c
      have hwe : inner ℝ w e = -(3 / 2 : ℝ) * inner ℝ p u := by
        simp only [w, isL, isl, isn, he, hb1e, u]; ring
      have hwz : inner ℝ w (rotVec g z) = -(3 / 2 : ℝ) * inner ℝ p z := by
        have hez : inner ℝ e (rotVec g z) = inner ℝ z u := by rw [icV, rot_adj]
        simp only [w, b1g, isL, isl, rot_inn g p z, hez, u]; ring
      dsimp only [kr3, phi]
      rw [iar, isr, isr, hwe, hwz, rot_adj g z e, rNm]; dsimp only [u, z]; ring
    let F13 : SO3 → Vec3 → ℝ := fun g y => rho y * phi g (y - c)
    have hcu : Continuous (fun gy : SO3 × Vec3 => rotVec gy.1⁻¹ e) :=
      (cRL e).comp (continuous_inv.comp continuous_fst)
    have hcz : Continuous (fun gy : SO3 × Vec3 => gy.2 - c) := continuous_snd.sub continuous_const
    have hpu := (continuous_const (y := p)).inner (𝕜 := ℝ) hcu
    have hzu := hcz.inner (𝕜 := ℝ) hcu
    have hpz := (continuous_const (y := p)).inner (𝕜 := ℝ) hcz; have hzn2 := hcz.norm.pow 2
    have hcont13 : Continuous (fun gy : SO3 × Vec3 => phi gy.1 (gy.2 - c)) :=
      cAdd (cSub (cSub ((cMul hpu (hzu.pow 3)).const_mul _)
        (cMul ((cMul hpu hzu).const_mul _) hzn2))
        (cMul ((hzu.pow 2).const_mul _) hpz)) ((cMul hzn2 hpz).const_mul _)
    have hintF13 : Integrable (uncurry F13) (mu.prod volume) :=
      hah (B := 60 * ‖p‖ * R ^ 3) (by positivity)
        ((hint.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).mul
          hcont13.aestronglyMeasurable) (fun g y => by
          by_cases hy : ‖y - c‖ ≤ R
          · have hu1 : ‖rotVec g⁻¹ e‖ = 1 := by rw [rNm, he]
            have hpu : |inner ℝ p (rotVec g⁻¹ e)| ≤ ‖p‖ := by
              simpa only [hu1, mul_one] using ain p (rotVec g⁻¹ e)
            have hzu0 : |inner ℝ (y - c) (rotVec g⁻¹ e)| ≤ ‖y - c‖ := by
              simpa only [hu1, mul_one] using ain (y - c) (rotVec g⁻¹ e)
            have hzu : |inner ℝ (y - c) (rotVec g⁻¹ e)| ≤ R := hzu0.trans hy
            have hpz : |inner ℝ p (y - c)| ≤ ‖p‖ * R := (ain p (y - c)).trans
                (mll hy (norm_nonneg p))
            have hz2 : ‖y - c‖ ^ 2 ≤ R ^ 2 := pl0 (norm_nonneg _) hy 2
            have hzu2 : (inner ℝ (y - c) (rotVec g⁻¹ e)) ^ 2 ≤ R ^ 2 := by
              rw [← sq_abs]; exact pl0 (ann _) hzu 2
            have hzu3 : |(inner ℝ (y - c) (rotVec g⁻¹ e)) ^ 3| ≤ R ^ 3 := by
              rw [abs_pow]; exact pl0 (ann _) hzu 3
            have t1 : |inner ℝ p (rotVec g⁻¹ e) *
                (inner ℝ (y - c) (rotVec g⁻¹ e)) ^ 3| ≤ ‖p‖ * R ^ 3 := by
              rw [abs_mul]; exact mul_le_mul hpu hzu3 (ann _) (norm_nonneg p)
            have t2 : |inner ℝ p (rotVec g⁻¹ e) *
                inner ℝ (y - c) (rotVec g⁻¹ e)| * ‖y - c‖ ^ 2 ≤ ‖p‖ * R ^ 3 := by
              rw [abs_mul]
              exact (mul_le_mul (mul_le_mul hpu hzu (ann _) (norm_nonneg p)) hz2
                (s0n _) (by positivity)).trans_eq (by ring)
            have t3 : (inner ℝ (y - c) (rotVec g⁻¹ e)) ^ 2 *
                |inner ℝ p (y - c)| ≤ ‖p‖ * R ^ 3 :=
              (mul_le_mul hzu2 hpz (ann _) (s0n R)).trans_eq (by ring)
            have t4 : ‖y - c‖ ^ 2 * |inner ℝ p (y - c)| ≤ ‖p‖ * R ^ 3 :=
              (mul_le_mul hz2 hpz (ann _) (s0n R)).trans_eq (by ring)
            have hphi : |phi g (y - c)| ≤ 60 * ‖p‖ * R ^ 3 := by
              dsimp only [phi]
              have q1 : |(105 / 4 : ℝ) * (inner ℝ p (rotVec g⁻¹ e) *
                  (inner ℝ (y - c) (rotVec g⁻¹ e)) ^ 3)| ≤
                  (105 / 4) * (‖p‖ * R ^ 3) := by
                rw [abs_mul, abs_of_pos (by norm_num)]; linarith
              have q2 : |(45 / 4 : ℝ) * (inner ℝ p (rotVec g⁻¹ e) *
                  inner ℝ (y - c) (rotVec g⁻¹ e)) * ‖y - c‖ ^ 2| ≤
                  (45 / 4) * (‖p‖ * R ^ 3) := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num),
                  abs_of_nonneg (s0n ‖y - c‖)]; linarith
              have q3 : |(45 / 4 : ℝ) * (inner ℝ (y - c) (rotVec g⁻¹ e)) ^ 2 *
                  inner ℝ p (y - c)| ≤ (45 / 4) * (‖p‖ * R ^ 3) := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num),
                  abs_of_nonneg (s0n (inner ℝ (y - c) (rotVec g⁻¹ e)))]; linarith
              have q4 : |(9 / 4 : ℝ) * (‖y - c‖ ^ 2 * inner ℝ p (y - c))| ≤
                  (9 / 4) * (‖p‖ * R ^ 3) := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num),
                  abs_of_nonneg (s0n ‖y - c‖)]; linarith
              have ab {X Y CX CY : ℝ} (hX : |X| ≤ CX) (hY : |Y| ≤ CY) : |X + Y| ≤ CX + CY :=
                (abs_add_le X Y).trans (add_le_add hX hY)
              have sb {X Y CX CY : ℝ} (hX : |X| ≤ CX) (hY : |Y| ≤ CY) : |X - Y| ≤ CX + CY :=
                (abs_sub X Y).trans (add_le_add hX hY)
              exact (ab (sb (sb q1 q2) q3) q4).trans
                (by linarith [mnn (norm_nonneg p) (pnn hR 3)])
            rw [norm_eq_abs, abs_mul, mul_comm, norm_eq_abs]
            exact mlr hphi (ann _)
          · simp only [F13, hsupp y (lt_of_not_ge hy), zero_mul, norm_zero, mul_zero, le_rfl])
    simp_rw [hcN]; rw [icm, integral_integral_swap hintF13]
    have hinner0 : ∀ y : Vec3, (∫ g : SO3, F13 g y ∂mu) = 0 := fun y => by
      let z := y - c; simp only [F13]; rw [icm]
      have hcf : Continuous (fun u : Vec3 => (105 / 4 : ℝ) * (inner ℝ p u * (inner ℝ z u) ^ 3) -
          (45 / 4 : ℝ) * (inner ℝ p u * inner ℝ z u) * ‖z‖ ^ 2 -
          (45 / 4 : ℝ) * (inner ℝ z u) ^ 2 * inner ℝ p z +
          (9 / 4 : ℝ) * (‖z‖ ^ 2 * inner ℝ p z)) :=
        (((((continuous_const.inner continuous_id).mul
          ((continuous_const.inner continuous_id).pow 3)).const_mul _).sub
          ((((continuous_const.inner continuous_id).mul
            (continuous_const.inner continuous_id)).const_mul _).mul continuous_const)).sub
          ((((continuous_const.inner continuous_id).pow 2).const_mul _).mul continuous_const)).add
          continuous_const
      dsimp only [phi]; rw [sIv mu e (F := _) hcf]
      have hcp : Continuous (fun g : SO3 => inner ℝ (rotVec g e) p) :=
        (cRL e).inner continuous_const
      have hczg : Continuous (fun g : SO3 => inner ℝ (rotVec g e) z) :=
        (cRL e).inner continuous_const
      have i1 : Integrable (fun g : SO3 => (105 / 4 : ℝ) *
          (inner ℝ (rotVec g e) p * (inner ℝ (rotVec g e) z) ^ 3)) mu :=
        ((hcp.mul (hczg.pow 3)).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
      have i2 : Integrable (fun g : SO3 => (45 / 4 : ℝ) *
          (inner ℝ (rotVec g e) p * inner ℝ (rotVec g e) z) * ‖z‖ ^ 2) mu :=
        (((hcp.mul hczg).const_mul _).mul continuous_const).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have i3 : Integrable (fun g : SO3 => (45 / 4 : ℝ) *
          (inner ℝ (rotVec g e) z) ^ 2 * inner ℝ p z) mu :=
        (((hczg.pow 2).const_mul _).mul continuous_const).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      simp_rw [icV (rotVec _ e) p, icV (rotVec _ e) z]
      rw [iaddR (subI (subI i1 i2) i3) (integrable_const _), isubR (subI i1 i2) i3,
        isubR i1 i2, icm, imc,
        icm, imc, icm, integral_const,
        probReal_univ, one_smul, show (fun g : SO3 => inner ℝ (rotVec g e) p *
          (inner ℝ (rotVec g e) z) ^ 3) = fun g =>
          inner ℝ (rotVec g e) p * inner ℝ (rotVec g e) z *
          inner ℝ (rotVec g e) z * inner ℝ (rotVec g e) z from
          funext fun g => by ring, sM4 mu e p z z z, so3_mom mu e p z,
        sPw mu e z 2 (bL rfl)]
      simp only [even_two, ↓reduceIte, he, one_pow, one_mul, isn, z]; ring
    simp only [hinner0, izR, mul_zero]
  exact ⟨h1, h2⟩
private lemma rSh_bd [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    {rho : Vec3 → ℝ} {c r0 : Vec3} {R : ℝ}
    (hint : Integrable rho) (hnn : ∀ x, 0 ≤ rho x)
    (hsupp : ∀ x, R < ‖x - c‖ → rho x = 0) (hm : 0 < totalMass rho)
    (hR : 0 ≤ R) (hD_pos : 0 < ‖c - r0‖) (hDR : 40 * R ≤ ‖c - r0‖) :
    |radialShift rho c r0 mu - quadrupoleDipoleCoeff rho c / ‖c - r0‖ ^ 3| ≤
      200000000 * R ^ 5 / ‖c - r0‖ ^ 4 := by
  let D : ℝ := ‖c - r0‖; let e : Vec3 := outwardUnit c r0
  have he : ‖e‖ = 1 := by
    simp only [e, outwardUnit, norm_smul, norm_eq_abs, abs_inv, abs_of_pos hD_pos, ic0 (hD_pos.ne')]
  have hr0 : c - D • e = r0 := by
    simp only [e, outwardUnit, D, smul_smul, mc0 (hD_pos.ne'), one_smul, sub_sub_cancel]
  have hdist : R < D := by linarith
  have hrad := (aCr mu hint hnn hsupp hm zero_lt_one zero_lt_one hR hdist).2
  let K1 := bMl kr1 rho c e; let K2 := bMl kr2 rho c e; let K3 := bMl kr3 rho c e
  let K4 := bMl kr4 rho c e; obtain ⟨hc1, hc2, hc3, hc4⟩ := con_ker e; have hb := kern_nbd he
  obtain ⟨hi1, hcont1, hn1⟩ := bMult_bd (e := e) (C := 4) (m := 1)
    (by norm_num) hc1 (fun z => by simpa only [pow_one] using (hb z).1) hint hnn hsupp hm hR
  obtain ⟨hi2, hcont2, hn2⟩ := bMult_bd (e := e) (C := 12) (m := 2)
    (by norm_num) hc2 (fun z => (hb z).2.1) hint hnn hsupp hm hR
  obtain ⟨hi3, hcont3, hn3⟩ := bMult_bd (e := e) (C := 34) (m := 3)
    (by norm_num) hc3 (fun z => (hb z).2.2.1) hint hnn hsupp hm hR
  obtain ⟨hi4, hcont4, hn4⟩ := bMult_bd (e := e) (C := 93) (m := 4)
    (by norm_num) hc4 (fun z => (hb z).2.2.2) hint hnn hsupp hm hR
  let a1 : SO3 → ℝ := fun g => inner ℝ (K1 g) e; let a2 : SO3 → ℝ := fun g => inner ℝ (K2 g) e
  let a3 : SO3 → ℝ := fun g => inner ℝ (K3 g) e; let a4 : SO3 → ℝ := fun g => inner ℝ (K4 g) e
  let b1 : SO3 → Vec3 := fun g => K1 g - a1 g • e; let b2 : SO3 → Vec3 := fun g => K2 g - a2 g • e
  let b3 : SO3 → Vec3 := fun g => K3 g - a3 g • e
  let psi1 : SO3 → ℝ := fun g => -(1 / 2 : ℝ) * a1 g
  let psi2 : SO3 → ℝ := fun g => -(1 / 2 : ℝ) * a2 g + 3 / 8 * a1 g ^ 2 - 3 / 4 * ‖b1 g‖ ^ 2
  let psi3 : SO3 → ℝ := fun g => -(1 / 2 : ℝ) * a3 g + 3 / 4 * a1 g * a2 g -
    3 / 2 * inner ℝ (b1 g) (b2 g) - 5 / 16 * a1 g ^ 3 + 15 / 8 * a1 g * ‖b1 g‖ ^ 2
  let psi4 : SO3 → ℝ := fun g => -(1 / 2 : ℝ) * a4 g + (3 / 8 * a2 g ^ 2 - 3 / 4 * ‖b2 g‖ ^ 2) +
    (3 / 4 * a1 g * a3 g - 3 / 2 * inner ℝ (b1 g) (b3 g)) +
    (-(15 / 16 : ℝ) * a1 g ^ 2 * a2 g + 15 / 8 * a2 g * ‖b1 g‖ ^ 2 +
      15 / 4 * a1 g * inner ℝ (b1 g) (b2 g)) +
    (35 / 128 * a1 g ^ 4 - 105 / 32 * a1 g ^ 2 * ‖b1 g‖ ^ 2 + 21 / 32 * ‖b1 g‖ ^ 4)
  have hca1 : Continuous a1 := hcont1.inner continuous_const
  have hca2 : Continuous a2 := hcont2.inner continuous_const
  have hca3 : Continuous a3 := hcont3.inner continuous_const
  have hca4 : Continuous a4 := hcont4.inner continuous_const
  have hcb1 : Continuous b1 := hcont1.sub (hca1.smul continuous_const)
  have hcb2 : Continuous b2 := hcont2.sub (hca2.smul continuous_const)
  have hcb3 : Continuous b3 := hcont3.sub (hca3.smul continuous_const)
  have hci {f : SO3 → ℝ} (hf : Continuous f) : Integrable f mu := iSO3 hf
  have hnb1 := hcb1.norm.pow 2; have h12 := hcb1.inner (𝕜 := ℝ) hcb2
  have hcpsi1 : Continuous psi1 := cCM hca1 _
  have hcpsi2 : Continuous psi2 := cSub (cAdd (cCM hca2 _) (cCM (hca1.pow 2) _)) (cCM hnb1 _)
  have hcpsi3 : Continuous psi3 := cAdd (cSub (cSub (cAdd (cCM hca3 _) (cMul (cCM hca1 _) hca2))
      (cCM h12 _)) (cCM (hca1.pow 3) _)) (cMul (cCM hca1 _) hnb1)
  have hcp4a : Continuous (fun g => -(1 / 2 : ℝ) * a4 g) := cCM hca4 _
  have hcp42 : Continuous (fun g => 3 / 8 * a2 g ^ 2 - 3 / 4 * ‖b2 g‖ ^ 2) :=
    cSub (cCM (hca2.pow 2) _) ((hcb2.norm.pow 2).const_mul _)
  have hcp41 : Continuous (fun g => 3 / 4 * a1 g * a3 g - 3 / 2 * inner ℝ (b1 g) (b3 g)) :=
    cSub (cMul (cCM hca1 _) hca3) ((hcb1.inner hcb3).const_mul _)
  have hcp43 : Continuous (fun g =>
      -(15 / 16 : ℝ) * a1 g ^ 2 * a2 g + 15 / 8 * a2 g * ‖b1 g‖ ^ 2 +
        15 / 4 * a1 g * inner ℝ (b1 g) (b2 g)) :=
    cAdd (cAdd (cMul (cCM (hca1.pow 2) _) hca2) (cMul (cCM hca2 _) hnb1)) (cMul (cCM hca1 _) h12)
  have hcp44 : Continuous (fun g =>
      35 / 128 * a1 g ^ 4 - 105 / 32 * a1 g ^ 2 * ‖b1 g‖ ^ 2 + 21 / 32 * ‖b1 g‖ ^ 4) :=
    cAdd (cSub (cCM (hca1.pow 4) _) (cMul (cCM (hca1.pow 2) _) hnb1))
      ((hcb1.norm.pow 4).const_mul _)
  have hcpsi4 : Continuous psi4 := cAdd (cAdd (cAdd (cAdd hcp4a hcp42) hcp41) hcp43) hcp44
  let p := centerOfMass rho - c; let Q := quadrupoleTensor rho c
  obtain ⟨_, hsymQ, htrQ⟩ := quad_stb hint hnn hsupp c
  obtain ⟨hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7⟩ := so3_qint mu he Q hsymQ htrQ p
  obtain ⟨ha4_0, h13_0⟩ := so3_hex0 mu hint hnn hsupp hm hR he
  have hfm := fun g => bMult_12 hint hnn hsupp hm he g
  have haM : Continuous (fun g : SO3 => rotVec g⁻¹ e) := (cRL e).comp continuous_inv
  have hed : Continuous (fun g : SO3 => quadForm Q (rotVec g⁻¹ e)) :=
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((cAp i).mul continuous_const).mul
        (cAp j))).comp haM
  have hej : Continuous (fun g : SO3 => inner ℝ p (rotVec g⁻¹ e)) :=
    continuous_const.inner haM
  have hfx : (∫ g : SO3, psi1 g ∂mu) = 0 := by
    have heq : psi1 = fun g => inner ℝ p (rotVec g⁻¹ e) := by
      funext g; dsimp only [psi1, a1, K1, p]; rw [(hfm g).2.1]; ring
    rw [heq]; exact so3_integral_odd_rotVec mu he (continuous_const.inner continuous_id)
      (fun u => by rw [inner_neg_right])
  have heM : (∫ g : SO3, psi2 g ∂mu) = 0 := by
    have heq : psi2 = fun g => (-(3 / 4 : ℝ)) * quadForm Q (rotVec g⁻¹ e) +
        (9 / 4 : ℝ) * (inner ℝ p (rotVec g⁻¹ e)) ^ 2 - (3 / 4 : ℝ) * ‖p‖ ^ 2 := by
      funext g; obtain ⟨_, ha1g, _, hb1sq, _, ha2g, _, _⟩ := hfm g
      dsimp only [psi2, a1, a2, b1, K1, K2, p, Q]; rw [hb1sq, ha1g, ha2g]; ring
    have hq_i : Integrable (fun g : SO3 => quadForm Q (rotVec g⁻¹ e)) mu := hci hed
    have hp_i : Integrable (fun g : SO3 => (inner ℝ p (rotVec g⁻¹ e)) ^ 2) mu := hci (hej.pow 2)
    have hfW : Integrable
        (fun g : SO3 => -(3 / 4 : ℝ) * quadForm Q (rotVec g⁻¹ e)) mu := cmI hq_i _
    have hgw : Integrable (fun g : SO3 => (9 / 4 : ℝ) * (inner ℝ p (rotVec g⁻¹ e)) ^ 2) mu :=
      cmI hp_i _
    rw [heq, isubR (addI hfW hgw) (integrable_const _), iaddR hfW hgw, icm, icm,
      integral_const, probReal_univ, one_smul, hQ1, hQ6]; ring
  have heD : (∫ g : SO3, psi3 g ∂mu) = 0 := by
    have hfC : ∀ g : SO3, a3 g = (totalMass rho)⁻¹ * ∫ y : Vec3, rho y *
        ((-10 : ℝ) * (inner ℝ (y - c) (rotVec g⁻¹ e)) ^ 3 +
          6 * inner ℝ (y - c) (rotVec g⁻¹ e) * ‖y - c‖ ^ 2) := fun g => by
      simp only [a3, K3, bMl, isl]; congr 1
      have hclm : (∫ y : Vec3, inner ℝ e (rho y • kr3 e (rotVec g (y - c)))) =
          inner ℝ e (∫ y : Vec3, rho y • kr3 e (rotVec g (y - c))) :=
        (innerSL ℝ e).integral_comp_comm (hi3 g)
      rw [icV e, ← hclm]; refine congr_arg _ (funext fun y => ?_)
      rw [isr]; congr 1
      rw [kr3, iar, isr, isr, isn, he, icV (rotVec g (y - c)) e, rot_adj g (y - c) e, rNm]; ring
    let F3 : Vec3 → ℝ := fun u => -(1 / 2 : ℝ) * ((totalMass rho)⁻¹ * ∫ y : Vec3, rho y *
        ((-10 : ℝ) * (inner ℝ (y - c) u) ^ 3 + 6 * inner ℝ (y - c) u * ‖y - c‖ ^ 2)) +
      (3 / 4 : ℝ) * (-2 * inner ℝ p u) * ((3 / 2 : ℝ) * quadForm Q u) -
      (3 / 2 : ℝ) * (inner ℝ p u * quadForm Q u - inner ℝ p (mVc Q u)) -
      (5 / 16 : ℝ) * (-2 * inner ℝ p u) ^ 3 +
      (15 / 8 : ℝ) * (-2 * inner ℝ p u) * (‖p‖ ^ 2 - (inner ℝ p u) ^ 2)
    have hdO : psi3 = fun g => F3 (rotVec g⁻¹ e) := by
      funext g; obtain ⟨_, ha1g, _, hb1sq, _, ha2g, _, hb12g⟩ := hfm g
      dsimp only [psi3, F3, p, Q]; rw [hfC g]
      dsimp only [a1, a2, b1, b2, K1, K2]; rw [hb12g, hb1sq, ha1g, ha2g]
    have hodd3 : ∀ u : Vec3, F3 (-u) = -F3 u := fun u => by
      have hdB : quadForm Q (-u) = quadForm Q u := by
        simp only [quadForm, neg_apply]; exact sum_congr rfl fun i _ =>
          sum_congr rfl fun j _ => by ring
      have heZ : mVc Q (-u) = -mVc Q u := map_neg (toEuclideanLin Q) u
      have hdF : (∫ y : Vec3, rho y * ((-10 : ℝ) * (inner ℝ (y - c) (-u)) ^ 3 +
          6 * inner ℝ (y - c) (-u) * ‖y - c‖ ^ 2)) =
          -∫ y : Vec3, rho y * ((-10 : ℝ) * (inner ℝ (y - c) u) ^ 3 +
          6 * inner ℝ (y - c) u * ‖y - c‖ ^ 2) := by
        rw [← integral_neg]; refine congr_arg _ (funext fun y => ?_)
        simp only [inner_neg_right]; ring
      dsimp only [F3]; rw [hdF, hdB, heZ]; simp only [inner_neg_right]; ring
    obtain ⟨h, hh⟩ := so3_sph e (-e) he (by rw [norm_neg, he])
    have hmr := integral_map ((continuous_const_mul h⁻¹).measurable.aemeasurable (μ := mu))
      hcpsi3.aestronglyMeasurable
    rw [map_mul_left_eq_self mu h⁻¹] at hmr
    have hneg : (∫ g : SO3, psi3 g ∂mu) = -∫ g : SO3, psi3 g ∂mu :=
      hmr.trans ((congr_arg _ (funext fun g => by
        simp only [hdO, mul_inv_rev, inv_inv, rot_mul, hh, rot_neg, hodd3])).trans
        (integral_neg _))
    linarith
  have hff : (∫ g : SO3, psi4 g ∂mu) = quadrupoleDipoleCoeff rho c := by
    have hcmv : Continuous (fun g : SO3 => ‖mVc Q (rotVec g⁻¹ e)‖ ^ 2) :=
      ((toEuclideanLin Q).toContinuousLinearMap.continuous.comp haM).norm.pow 2
    have hcpQu : Continuous (fun g : SO3 => inner ℝ p (mVc Q (rotVec g⁻¹ e))) :=
      continuous_const.inner ((toEuclideanLin Q).toContinuousLinearMap.continuous.comp haM)
    have hcqf := hed; have hcpu := hej
    have h4_a : (∫ g : SO3, -(1 / 2 : ℝ) * a4 g ∂mu) = 0 := by rw [icm, ha4_0, mul_zero]
    have hgV : (∫ g : SO3, (3 / 8 * a2 g ^ 2 - 3 / 4 * ‖b2 g‖ ^ 2) ∂mu) =
        -(3 / 80 : ℝ) * frobNormSq Q := by
      have heq : (fun g : SO3 => 3 / 8 * a2 g ^ 2 - 3 / 4 * ‖b2 g‖ ^ 2) = fun g =>
          (51 / 32 : ℝ) * quadForm Q (rotVec g⁻¹ e) ^ 2 -
          (3 / 4 : ℝ) * ‖mVc Q (rotVec g⁻¹ e)‖ ^ 2 := by
        funext g; obtain ⟨_, _, _, _, _, ha2g, hb2sq, _⟩ := hfm g
        dsimp only [a2, b2, K2, Q]; rw [hb2sq, ha2g]; ring
      have j1 : Integrable (fun g : SO3 => (51 / 32 : ℝ) * quadForm Q (rotVec g⁻¹ e) ^ 2) mu :=
        hci (cCM (hcqf.pow 2) _)
      have j2 : Integrable (fun g : SO3 => (3 / 4 : ℝ) * ‖mVc Q (rotVec g⁻¹ e)‖ ^ 2) mu :=
        hci (cCM hcmv _)
      rw [heq, isubR j1 j2, icm, icm, hQ3, hQ2]; ring
    have hgl : (∫ g : SO3, (-(15 / 16 : ℝ) * a1 g ^ 2 * a2 g + 15 / 8 * a2 g * ‖b1 g‖ ^ 2 +
        15 / 4 * a1 g * inner ℝ (b1 g) (b2 g)) ∂mu) = (3 / 8 : ℝ) * quadForm Q p := by
      have heq : (fun g : SO3 => -(15 / 16 : ℝ) * a1 g ^ 2 * a2 g + 15 / 8 * a2 g * ‖b1 g‖ ^ 2 +
          15 / 4 * a1 g * inner ℝ (b1 g) (b2 g)) = fun g =>
          (-(255 / 16 : ℝ)) * ((inner ℝ p (rotVec g⁻¹ e)) ^ 2 * quadForm Q (rotVec g⁻¹ e)) +
          ((45 / 16 : ℝ) * ‖p‖ ^ 2) * quadForm Q (rotVec g⁻¹ e) +
          (15 / 2 : ℝ) * (inner ℝ p (rotVec g⁻¹ e) * inner ℝ p (mVc Q (rotVec g⁻¹ e))) := by
        funext g; obtain ⟨_, ha1g, _, hb1sq, _, ha2g, _, hb12g⟩ := hfm g
        dsimp only [a1, a2, b1, b2, K1, K2, p, Q]; rw [hb12g, hb1sq, ha1g, ha2g]; ring
      have j1 : Integrable (fun g : SO3 => (-(255 / 16 : ℝ)) *
          ((inner ℝ p (rotVec g⁻¹ e)) ^ 2 * quadForm Q (rotVec g⁻¹ e))) mu :=
        hci (((hcpu.pow 2).mul hcqf).const_mul _)
      have j2 : Integrable (fun g : SO3 =>
          ((45 / 16 : ℝ) * ‖p‖ ^ 2) * quadForm Q (rotVec g⁻¹ e)) mu := hci (cCM hcqf _)
      have j3 : Integrable (fun g : SO3 => (15 / 2 : ℝ) * (inner ℝ p (rotVec g⁻¹ e) *
            inner ℝ p (mVc Q (rotVec g⁻¹ e)))) mu :=
        hci ((hcpu.mul hcpQu).const_mul _)
      rw [heq, iaddR (addI j1 j2) j3, iaddR j1 j2, icm, icm, icm, hQ5, hQ1, hQ4]; ring
    have heF : (∫ g : SO3, (35 / 128 * a1 g ^ 4 - 105 / 32 * a1 g ^ 2 * ‖b1 g‖ ^ 2 +
        21 / 32 * ‖b1 g‖ ^ 4) ∂mu) = -(21 / 40 : ℝ) * ‖p‖ ^ 4 := by
      have heq : (fun g : SO3 => 35 / 128 * a1 g ^ 4 - 105 / 32 * a1 g ^ 2 * ‖b1 g‖ ^ 2 +
          21 / 32 * ‖b1 g‖ ^ 4) = fun g =>
          (581 / 32 : ℝ) * (inner ℝ p (rotVec g⁻¹ e)) ^ 4 -
          ((231 / 16 : ℝ) * ‖p‖ ^ 2) * (inner ℝ p (rotVec g⁻¹ e)) ^ 2 +
          (21 / 32 : ℝ) * ‖p‖ ^ 4 := by
        funext g; obtain ⟨_, ha1g, _, hb1sq, _, _, _, _⟩ := hfm g
        dsimp only [a1, b1, K1, p]; rw [show ‖K1 g - (inner ℝ (K1 g) e) • e‖ ^ 4 =
          (‖K1 g - (inner ℝ (K1 g) e) • e‖ ^ 2) ^ 2 by ring, hb1sq, ha1g]; ring
      have j1 : Integrable (fun g : SO3 => (581 / 32 : ℝ) * (inner ℝ p (rotVec g⁻¹ e)) ^ 4) mu :=
        hci (cCM (hcpu.pow 4) _)
      have j2 : Integrable (fun g : SO3 =>
            ((231 / 16 : ℝ) * ‖p‖ ^ 2) * (inner ℝ p (rotVec g⁻¹ e)) ^ 2) mu :=
        hci (cCM (hcpu.pow 2) _)
      rw [heq, iaddR (subI j1 j2) (integrable_const _), isubR j1 j2, icm,
        icm, integral_const, probReal_univ, one_smul, hQ7, hQ6]; ring
    have hsmI : (∫ g : SO3, psi4 g ∂mu) = (∫ g : SO3, -(1 / 2 : ℝ) * a4 g ∂mu) +
        (∫ g : SO3, (3 / 8 * a2 g ^ 2 - 3 / 4 * ‖b2 g‖ ^ 2) ∂mu) +
        (∫ g : SO3, (3 / 4 * a1 g * a3 g - 3 / 2 * inner ℝ (b1 g) (b3 g)) ∂mu) +
        (∫ g : SO3, (-(15 / 16 : ℝ) * a1 g ^ 2 * a2 g + 15 / 8 * a2 g * ‖b1 g‖ ^ 2 +
          15 / 4 * a1 g * inner ℝ (b1 g) (b2 g)) ∂mu) +
        (∫ g : SO3, (35 / 128 * a1 g ^ 4 - 105 / 32 * a1 g ^ 2 * ‖b1 g‖ ^ 2 +
          21 / 32 * ‖b1 g‖ ^ 4) ∂mu) := by
      dsimp only [psi4]
      rw [iaddR (addI (addI (addI (hci hcp4a) (hci hcp42)) (hci hcp41)) (hci hcp43)) (hci hcp44),
        iaddR (addI (addI (hci hcp4a) (hci hcp42)) (hci hcp41)) (hci hcp43),
        iaddR (addI (hci hcp4a) (hci hcp42)) (hci hcp41),
        iaddR (hci hcp4a) (hci hcp42)]
    have hfZ : (∫ g : SO3, (3 / 4 * a1 g * a3 g - 3 / 2 * inner ℝ (b1 g) (b3 g)) ∂mu) = 0 := h13_0
    rw [hsmI, h4_a, hgV, hfZ, hgl, heF, (qAx hint hnn hsupp hm).2.2.2.1]; ring
  let t : ℝ := D⁻¹; let resp : SO3 → ℝ := fun g => inner ℝ (nFc rho r0 c g) e /
      (‖nFc rho r0 c g‖ * sqrt ‖nFc rho r0 c g‖) - 1
  let poly : SO3 → ℝ := fun g => psi1 g * t + psi2 g * t ^ 2 + psi3 g * t ^ 3 + psi4 g * t ^ 4
  have hpEr : ∀ g : SO3, |resp g - poly g| ≤ 200000000 * (R * t) ^ 5 := by
    intro g; obtain ⟨hrem, hd⟩ := nF_mult hint hnn hsupp hm hR he hD_pos hDR g; rw [hr0] at hrem hd
    have hrt : R * t ≤ 1 / 40 := by
      simp only [t]; rw [← div_eq_mul_inv, div_le_iff₀ hD_pos]; linarith
    have hrr := resp_4t he hR (inv_nonneg.mpr hD_pos.le) hrt
      (by simpa only [div_eq_mul_inv, t] using hd)
      (by simpa only [pow_one] using hn1 g) (hn2 g) (hn3 g) (hn4 g)
      (by simpa only [div_eq_mul_inv, t] using hrem)
    have hbZ : e + (nFc rho r0 c g - e) = nFc rho r0 c g := add_sub_cancel _ _
    simpa only [hbZ, resp, poly, psi1, psi2, psi3, psi4, a1, a2, a3, a4, b1, b2, b3,
      K1, K2, K3, K4, t] using hrr
  have hplI : (∫ g : SO3, poly g ∂mu) = quadrupoleDipoleCoeff rho c * t ^ 4 := by
    dsimp only [poly]; have m1 := (hci hcpsi1).mul_const t
    have m2 := (hci hcpsi2).mul_const (t ^ 2); have m3 := (hci hcpsi3).mul_const (t ^ 3)
    have m4 := (hci hcpsi4).mul_const (t ^ 4)
    have m1' : Integrable (fun g : SO3 => psi1 g * t) mu := m1
    have m2' : Integrable (fun g : SO3 => psi2 g * t ^ 2) mu := m2
    have m3' : Integrable (fun g : SO3 => psi3 g * t ^ 3) mu := m3
    have m4' : Integrable (fun g : SO3 => psi4 g * t ^ 4) mu := m4
    rw [iaddR (addI (addI m1' m2') m3') m4', iaddR (addI m1' m2') m3', iaddR m1' m2',
      imc, imc, imc, imc,
      hfx, heM, heD, hff]; ring
  have heT : Continuous (nFc rho r0 c) := Continuous.const_smul (con_rot hint hsupp 1 1 hR hdist)
      (-(‖c - r0‖ ^ 2 / totalMass rho))
  have hbT : ∀ g : SO3, 0 < ‖nFc rho r0 c g‖ := fun g => norm_pos_iff.mpr fun h0 => by
      have hp := nor_inn hint hnn hsupp hm hR hdist g
      rw [h0, inner_zero_left] at hp; exact lt_irrefl 0 hp
  have hdt : Continuous resp := ((heT.inner continuous_const).div
      (heT.norm.mul (Real.continuous_sqrt.comp heT.norm))
      (fun g => ne_of_gt (mul_pos (hbT g) (sqrt_pos.mpr (hbT g))))).sub
      continuous_const
  have hdc : Continuous poly := cAdd (cAdd (cAdd (hcpsi1.mul_const _)
    (hcpsi2.mul_const _)) (hcpsi3.mul_const _)) (hcpsi4.mul_const _)
  have hiDf : |∫ g : SO3, (resp g - poly g) ∂mu| ≤ 200000000 * (R * t) ^ 5 := by
    rw [← norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
    calc (∫ g : SO3, ‖resp g - poly g‖ ∂mu) ≤ ∫ _ : SO3, (200000000 * (R * t) ^ 5) ∂mu :=
          integral_mono (hci (hdt.sub hdc)).norm
            (integrable_const _) (fun g => by rw [norm_eq_abs]; exact hpEr g)
      _ = 200000000 * (R * t) ^ 5 := by rw [integral_const, probReal_univ, one_smul]
  rw [isubR (hci hdt) (hci hdc), hplI] at hiDf
  have hfU : D ≠ 0 := hD_pos.ne'
  have hlhs : radialShift rho c r0 mu - quadrupoleDipoleCoeff rho c / D ^ 3 =
      D * ((∫ g : SO3, resp g ∂mu) - quadrupoleDipoleCoeff rho c * t ^ 4) := by
    rw [hrad, mul_sub]; dsimp only [resp, D, e, t]; congr 1
    change quadrupoleDipoleCoeff rho c / D ^ 3 = D * (quadrupoleDipoleCoeff rho c * D⁻¹ ^ 4)
    simp only [div_eq_mul_inv, inv_pow, show D ^ 4 = D ^ 3 * D by ring, mul_inv]; symm
    trans (D * D⁻¹) * (quadrupoleDipoleCoeff rho c * (D ^ 3)⁻¹)
    · ring
    · rw [mc0 hfU, one_mul]
  rw [hlhs, abs_mul, abs_of_pos hD_pos]
  calc D * |(∫ g : SO3, resp g ∂mu) - quadrupoleDipoleCoeff rho c * t ^ 4|
      ≤ D * (200000000 * (R * t) ^ 5) := mll hiDf hD_pos.le
    _ = 200000000 * R ^ 5 / D ^ 4 := by
        dsimp only [t]; rw [mul_pow, inv_pow, eq_div_iff (pnz 4 hfU),
          show D * (200000000 * (R ^ 5 * (D ^ 5)⁻¹)) * D ^ 4 =
            200000000 * R ^ 5 * ((D ^ 5)⁻¹ * D ^ 5) by ring,
          ic0 (pnz 5 hfU), mul_one]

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
  obtain ⟨_, hsymQc, htrQc⟩ := quad_stb hint hnn hsupp (centerOfMass rho)
  obtain ⟨_, _, _, hcoeff, _, _, hc3_max⟩ := qAx hint hnn hsupp hm
  have hbQ : |quadrupoleDipoleCoeff rho c| ≤ (3 / 2 : ℝ) * R ^ 4 := by
    simpa only [max_eq_left hR] using hc3_max
  have hfin : ∀ r0 : Vec3, 0 < ‖c - r0‖ → 40 * R ≤ ‖c - r0‖ →
      |radialShift rho c r0 mu - quadrupoleDipoleCoeff rho c / ‖c - r0‖ ^ 3| ≤
          200000000 * R ^ 5 / ‖c - r0‖ ^ 4 ∧
      ‖avgCenterOfGravity rho gConst mExt r0 c mu - c‖ ≤ 5000002 * R ^ 4 / ‖c - r0‖ ^ 3 := by
    intro r0 hD hDR; have herr := rSh_bd mu hint hnn hsupp hm hR hD hDR; refine ⟨herr, ?_⟩
    have hdist : R < ‖c - r0‖ := by linarith
    have hcol := (aCr mu hint hnn hsupp hm hg hmE hR hdist).1
    have he1 : ‖outwardUnit c r0‖ = 1 := by
      simp only [outwardUnit, norm_smul, norm_eq_abs, abs_inv, abs_of_pos hD, ic0 (hD.ne')]
    rw [hcol, norm_smul, he1, mul_one, norm_eq_abs]
    have h1 : |quadrupoleDipoleCoeff rho c / ‖c - r0‖ ^ 3| ≤
        (3 / 2 : ℝ) * R ^ 4 / ‖c - r0‖ ^ 3 := by
      rw [abs_div, abs_of_pos (pow_pos hD 3)]
      exact div_le_div_of_nonneg_right hbQ (pnn hD.le 3)
    have h2 : 200000000 * R ^ 5 / ‖c - r0‖ ^ 4 ≤ 5000000 * R ^ 4 / ‖c - r0‖ ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos hD 4) (pow_pos hD 3)]
      calc 200000000 * R ^ 5 * ‖c - r0‖ ^ 3
          = (5000000 * R ^ 4 * ‖c - r0‖ ^ 3) * (40 * R) := by ring
        _ ≤ (5000000 * R ^ 4 * ‖c - r0‖ ^ 3) * ‖c - r0‖ :=
          mll hDR (by positivity)
        _ = 5000000 * R ^ 4 * ‖c - r0‖ ^ 4 := by ring
    have h3 : |radialShift rho c r0 mu| ≤
        |radialShift rho c r0 mu - quadrupoleDipoleCoeff rho c / ‖c - r0‖ ^ 3| +
        |quadrupoleDipoleCoeff rho c / ‖c - r0‖ ^ 3| := by
      simpa only [sub_zero] using
        abs_sub_le (radialShift rho c r0 mu) (quadrupoleDipoleCoeff rho c / ‖c - r0‖ ^ 3) 0
    have h4 : (3 / 2 : ℝ) * R ^ 4 / ‖c - r0‖ ^ 3 + 5000000 * R ^ 4 / ‖c - r0‖ ^ 3 ≤
        5000002 * R ^ 4 / ‖c - r0‖ ^ 3 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right
        (by linarith [pnn hR 4]) (pnn hD.le 3)
    linarith
  have hlim : ∀ e : Vec3, ‖e‖ = 1 → Tendsto
        (fun D : ℝ => (D ^ 3) • (avgCenterOfGravity rho gConst mExt (c - D • e) c mu - c))
        atTop (nhds (quadrupoleDipoleCoeff rho c • e)) ∧
      Tendsto (fun D : ℝ => D ^ 3 * radialShift rho c (c - D • e) mu)
        atTop (nhds (quadrupoleDipoleCoeff rho c)) := by
    intro e he
    have hsc : Tendsto (fun D : ℝ => D ^ 3 * radialShift rho c (c - D • e) mu)
        atTop (nhds (quadrupoleDipoleCoeff rho c)) := by
      rw [Metric.tendsto_atTop]
      intro eps heps; refine ⟨max (40 * R + 1) (200000000 * R ^ 5 / eps + 1), fun D hD => ?_⟩
      have hD1 : 40 * R + 1 ≤ D := (le_max_left _ _).trans hD
      have hD2 : 200000000 * R ^ 5 / eps + 1 ≤ D := (le_max_right _ _).trans hD
      have hDp : 0 < D := by linarith
      have hsub : c - (c - D • e) = D • e := sub_sub_cancel c (D • e)
      have hDn : ‖c - (c - D • e)‖ = D := by
        rw [hsub, norm_smul, norm_eq_abs, abs_of_pos hDp, he, mul_one]
      have herr := rSh_bd mu hint hnn hsupp hm hR (by rw [hDn]; exact hDp) (by rw [hDn]; linarith)
      rw [hDn] at herr
      rw [dist_eq, show D ^ 3 * radialShift rho c (c - D • e) mu - quadrupoleDipoleCoeff rho c =
        D ^ 3 * (radialShift rho c (c - D • e) mu - quadrupoleDipoleCoeff rho c / D ^ 3) by
        rw [mul_sub, mul_div_cancel₀ _ (pnz 3 hDp.ne')],
        abs_mul, abs_of_pos (pow_pos hDp 3)]
      calc D ^ 3 * |radialShift rho c (c - D • e) mu - quadrupoleDipoleCoeff rho c / D ^ 3|
          ≤ D ^ 3 * (200000000 * R ^ 5 / D ^ 4) := mll herr (pnn hDp.le 3)
        _ = 200000000 * R ^ 5 / D := by
            rw [eq_div_iff hDp.ne', mul_comm (D ^ 3), mul_assoc, ← pow_succ,
              div_mul_cancel₀ _ (pnz 4 hDp.ne')]
        _ < eps := by
            rw [div_lt_iff₀ hDp]
            have : 200000000 * R ^ 5 / eps < D := by linarith
            have := (div_lt_iff₀ heps).mp this; linarith
    refine ⟨?_, hsc⟩
    have hvec : Tendsto (fun D : ℝ => (D ^ 3 * radialShift rho c (c - D • e) mu) • e)
        atTop (nhds (quadrupoleDipoleCoeff rho c • e)) := hsc.smul_const e
    refine hvec.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (R + 1)] with D hD
    have hDp : 0 < D := by linarith
    have hsub : c - (c - D • e) = D • e := sub_sub_cancel c (D • e)
    have hDn : ‖c - (c - D • e)‖ = D := by
      rw [hsub, norm_smul, norm_eq_abs, abs_of_pos hDp, he, mul_one]
    have hout : outwardUnit c (c - D • e) = e := by
      rw [outwardUnit, hDn, hsub, smul_smul, ic0 (hDp.ne'), one_smul]
    rw [(aCr mu hint hnn hsupp hm hg hmE hR (by rw [hDn]; linarith)).1, hout, smul_smul]
  have hsep : ∀ r0 : Vec3, R < ‖c - r0‖ →
      ‖avgCenterOfGravity rho gConst mExt r0 c mu - centerOfMass rho‖ =
        ‖radialShift rho c r0 mu • outwardUnit c r0 - (centerOfMass rho - c)‖ := by
    intro r0 hdist; have hcol := (aCr mu hint hnn hsupp hm hg hmE hR hdist).1
    refine congr_arg norm ?_
    rw [show avgCenterOfGravity rho gConst mExt r0 c mu - centerOfMass rho =
      (avgCenterOfGravity rho gConst mExt r0 c mu - c) - (centerOfMass rho - c) by abel, hcol]
  have hne : quadrupoleDipoleCoeff rho c ≠ 0 → ∃ D0 : ℝ, R < D0 ∧ ∀ r0 : Vec3, D0 ≤ ‖c - r0‖ →
        avgCenterOfGravity rho gConst mExt r0 c mu ≠ c ∧
        (0 < quadrupoleDipoleCoeff rho c → 0 < radialShift rho c r0 mu) ∧
        (quadrupoleDipoleCoeff rho c < 0 → radialShift rho c r0 mu < 0) := by
    intro hc3; have habs : 0 < |quadrupoleDipoleCoeff rho c| := abs_pos.mpr hc3
    refine ⟨max (40 * R + 1) (400000000 * R ^ 5 / |quadrupoleDipoleCoeff rho c| + 1),
      lt_of_lt_of_le (by linarith) (le_max_left _ _), fun r0 hD => ?_⟩
    have hD1 : 40 * R + 1 ≤ ‖c - r0‖ := (le_max_left _ _).trans hD
    have hD2 : 400000000 * R ^ 5 / |quadrupoleDipoleCoeff rho c| + 1 ≤ ‖c - r0‖ :=
      (le_max_right _ _).trans hD
    have hDp : 0 < ‖c - r0‖ := by linarith
    have herr := rSh_bd mu hint hnn hsupp hm hR hDp (by linarith)
    have hhalf : 200000000 * R ^ 5 / ‖c - r0‖ ^ 4 <
        |quadrupoleDipoleCoeff rho c| / (2 * ‖c - r0‖ ^ 3) := by
      rw [div_lt_div_iff₀ (pow_pos hDp 4) (mul_pos two_pos (pow_pos hDp 3))]
      have hlt : 400000000 * R ^ 5 < ‖c - r0‖ * |quadrupoleDipoleCoeff rho c| :=
        (div_lt_iff₀ habs).mp (by linarith)
      have := mul_lt_mul_of_pos_right hlt (pow_pos hDp 3); linarith
    have hpos : 0 < quadrupoleDipoleCoeff rho c → 0 < radialShift rho c r0 mu := fun hp => by
      rw [abs_of_pos hp] at hhalf; have hlo := (abs_le.mp herr).1
      have : 0 < quadrupoleDipoleCoeff rho c / (2 * ‖c - r0‖ ^ 3) :=
        div_pos hp (mul_pos two_pos (pow_pos hDp 3))
      have : quadrupoleDipoleCoeff rho c / ‖c - r0‖ ^ 3 -
          quadrupoleDipoleCoeff rho c / (2 * ‖c - r0‖ ^ 3) =
          quadrupoleDipoleCoeff rho c / (2 * ‖c - r0‖ ^ 3) := by
          rw [mul_comm (2 : ℝ), ← div_div]; ring
      linarith
    have hneg : quadrupoleDipoleCoeff rho c < 0 → radialShift rho c r0 mu < 0 := fun hn => by
      rw [abs_of_neg hn] at hhalf; have hhi := (abs_le.mp herr).2
      have : quadrupoleDipoleCoeff rho c / (2 * ‖c - r0‖ ^ 3) < 0 :=
        div_neg_of_neg_of_pos hn (mul_pos two_pos (pow_pos hDp 3))
      have : quadrupoleDipoleCoeff rho c / ‖c - r0‖ ^ 3 +
          (-quadrupoleDipoleCoeff rho c) / (2 * ‖c - r0‖ ^ 3) =
          quadrupoleDipoleCoeff rho c / (2 * ‖c - r0‖ ^ 3) := by
          rw [mul_comm (2 : ℝ), ← div_div]; ring
      linarith
    have hgm : radialShift rho c r0 mu ≠ 0 := by
      rcases lt_or_gt_of_ne hc3 with hn | hp
      · exact ne_of_lt (hneg hn)
      · exact ne_of_gt (hpos hp)
    refine ⟨fun heq => ?_, hpos, hneg⟩
    have hcol := (aCr mu hint hnn hsupp hm hg hmE hR (by linarith)).1
    rw [heq, sub_self] at hcol
    have he1 : ‖outwardUnit c r0‖ = 1 := by
      simp only [outwardUnit, norm_smul, norm_eq_abs, abs_inv, abs_of_pos hDp, ic0 (hDp.ne')]
    have := congr_arg norm hcol.symm
    rw [norm_zero, norm_smul, he1, mul_one, norm_eq_abs, abs_eq_zero] at this; exact hgm this
  exact ⟨⟨hsymQc, htrQc, hcoeff⟩, hfin, hlim, hsep, hne⟩

/-! ### 5: Universal central attraction and sharp `(3/32)` repulsion threshold -/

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
  let Qc := centralQuadrupole rho; let p := centerOfMass rho - c
  obtain ⟨_, _, htrQc⟩ := quad_stb hint hnn hsupp (centerOfMass rho)
  have hdC : 0 ≤ frobNormSq Qc := sum_nonneg fun i _ => sum_nonneg fun j _ => s0n _
  have han : 0 < frobNormSq Qc ↔ Qc ≠ 0 := by
    constructor
    · intro hpos h0; rw [h0] at hpos
      simp only [frobNormSq, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sum_const_zero, lt_self_iff_false] at hpos
    · intro hne; refine lt_of_le_of_ne hdC (Ne.symm fun h0 => hne ?_)
      ext i j; rw [Matrix.zero_apply]
      have hi : ∑ k : Fin 3, Qc i k ^ 2 = 0 := le_antisymm
        ((Finset.single_le_sum (f := fun i' => ∑ k : Fin 3, Qc i' k ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => s0n _) (mem_univ i)).trans h0.le)
        (sum_nonneg fun _ _ => s0n _)
      have hj : Qc i j ^ 2 = 0 := le_antisymm ((Finset.single_le_sum (f := fun k => Qc i k ^ 2)
          (fun _ _ => s0n _) (mem_univ j)).trans hi.le) (s0n _)
      exact sq_eq_zero_iff.mp hj
  have hcx : quadrupoleDipoleCoeff rho (centerOfMass rho) = -(3 / 80 : ℝ) * frobNormSq Qc := by
    simp only [quadrupoleDipoleCoeff, sub_self, quadForm, zero_apply, zero_mul, mul_zero,
      sum_const_zero, add_zero, Qc]
  have hpart1 : quadrupoleDipoleCoeff rho (centerOfMass rho) = -(3 / 80 : ℝ) * frobNormSq Qc ∧
      quadrupoleDipoleCoeff rho (centerOfMass rho) ≤ 0 ∧
      (quadrupoleDipoleCoeff rho (centerOfMass rho) < 0 ↔ Qc ≠ 0) :=
    ⟨hcx, by rw [hcx]; linarith,
      by rw [hcx, ← han]; constructor <;> intro h <;> linarith⟩
  have hcs := qf_sq_le Qc htrQc p
  have hpart2 : 0 < quadrupoleDipoleCoeff rho c →
      Qc ≠ 0 ∧ 0 < quadForm Qc p ∧ (3 / 32 : ℝ) * frobNormSq Qc < ‖p‖ ^ 4 := by
    intro hpos
    have hem : (1 / 4 : ℝ) * frobNormSq Qc < quadForm Qc p := by
      dsimp only [quadrupoleDipoleCoeff, Qc, p] at hpos; linarith
    have hfj : 0 < quadForm Qc p := lt_of_le_of_lt (by positivity) hem
    have hee : Qc ≠ 0 := fun h0 => by
      have : quadForm Qc p = 0 := by
        simp only [h0, quadForm, Matrix.zero_apply, mul_zero, zero_mul, sum_const_zero]
      linarith
    have heA : 0 < frobNormSq Qc := han.mpr hee
    have hsq : ((1 / 4 : ℝ) * frobNormSq Qc) ^ 2 < (2 / 3 : ℝ) * frobNormSq Qc * ‖p‖ ^ 4 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ hem (by positivity) two_ne_zero) hcs
    have hthr : (3 / 32 : ℝ) * frobNormSq Qc < ‖p‖ ^ 4 :=
      lt_of_mul_lt_mul_left (a := frobNormSq Qc) (by linarith) heA.le
    exact ⟨hee, hfj, hthr⟩
  have hpart3 : ‖p‖ ^ 4 ≤ (3 / 32 : ℝ) * frobNormSq Qc → quadrupoleDipoleCoeff rho c ≤ 0 := by
    intro hle; by_contra hgt; exact not_lt_of_ge hle (hpart2 (lt_of_not_ge hgt)).2.2
  have hpart4 : ∀ kappa : ℝ, 3 / 32 < kappa → (∀ p0 : Vec3, p0 ≠ 0 → ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
          Q ≠ 0 ∧ (∀ i j : Fin 3, Q i j = Q j i) ∧ (∑ i : Fin 3, Q i i = 0) ∧
          0 < -(3 / 80 : ℝ) * frobNormSq Q + (3 / 20 : ℝ) * quadForm Q p0 ∧
          (3 / 32 : ℝ) * frobNormSq Q < ‖p0‖ ^ 4 ∧ ‖p0‖ ^ 4 < kappa * frobNormSq Q) ∧
      (∃ lam : ℝ, 3 / 7 < lam ∧ lam < 1 ∧ 0 < paintedBallC3 lam ∧
        3 / 32 < lam ^ 2 / (6 * (1 - lam) ^ 2) ∧ lam ^ 2 / (6 * (1 - lam) ^ 2) < kappa) := by
    intro kappa hkap; let s : ℝ := min (sqrt (6 * kappa)) 1
    have h34 : (3 / 4 : ℝ) < sqrt (6 * kappa) := by
      rw [← sqrt_sq (q0 3 4)]; exact sqrt_lt_sqrt (by norm_num) (by linarith)
    have hhC : (3 / 4 : ℝ) < s := lt_min h34 (by norm_num); let t : ℝ := (3 / 4 + s) / 2
    have hgi : (3 / 4 : ℝ) < t := by dsimp only [t]; linarith
    have heI : t < s := by dsimp only [t]; linarith
    have haq : 0 < t := by linarith
    have hdu : (9 / 16 : ℝ) < t ^ 2 := by
      simpa only [show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num] using
        pow_lt_pow_left₀ hgi (by norm_num) two_ne_zero
    have hdQ : t ^ 2 < 6 * kappa := by
      have h1 : t < sqrt (6 * kappa) := lt_of_lt_of_le heI (min_le_left _ _)
      have h2 := pow_lt_pow_left₀ h1 haq.le two_ne_zero; have h6k : 0 ≤ 6 * kappa := by linarith
      rwa [sq_sqrt h6k] at h2
    refine ⟨fun p0 hp0 => ?_, ?_⟩
    · have hbm : 0 < ‖p0‖ := norm_pos_iff.mpr hp0; let alpha : ℝ := 1 / t
      have had : 0 < alpha := div_pos one_pos haq; have hhE : alpha < 4 / 3 := by
        dsimp only [alpha]; rw [div_lt_iff₀ haq]; linarith
      let Q : Matrix (Fin 3) (Fin 3) ℝ :=
        fun i j => alpha * (3 * p0 i * p0 j - if i = j then ‖p0‖ ^ 2 else 0)
      have hfQ : frobNormSq Q = 6 * alpha ^ 2 * ‖p0‖ ^ 4 := by
        simp only [frobNormSq, Q, sum_univ_three, ↓reduceIte, reduceEq,
          show ‖p0‖ ^ 4 = (‖p0‖ ^ 2) ^ 2 by ring, v3_nsq]; ring
      have hqQ : quadForm Q p0 = 2 * alpha * ‖p0‖ ^ 4 := by
        simp only [quadForm, Q, sum_univ_three, ↓reduceIte, reduceEq,
          show ‖p0‖ ^ 4 = (‖p0‖ ^ 2) ^ 2 by ring, v3_nsq]; ring
      have hQne : Q ≠ 0 := fun h0 => by
        have : frobNormSq Q = 0 := by
          simp only [h0, frobNormSq, Matrix.zero_apply, zero_pow two_ne_zero, sum_const_zero]
        have : 0 < 6 * alpha ^ 2 * ‖p0‖ ^ 4 := by positivity
        linarith
      have hsym : ∀ i j : Fin 3, Q i j = Q j i := fun i j => by
        by_cases hij : i = j
        · subst hij; rfl
        · simp only [Q, hij, Ne.symm hij, ↓reduceIte]; ring
      have htr : ∑ i : Fin 3, Q i i = 0 := by
        simp only [Q, sum_univ_three, ↓reduceIte, v3_nsq]; ring
      have hrep : 0 < -(3 / 80 : ℝ) * frobNormSq Q + (3 / 20 : ℝ) * quadForm Q p0 := by
        rw [hfQ, hqQ]
        have : -(3 / 80 : ℝ) * (6 * alpha ^ 2 * ‖p0‖ ^ 4) + (3 / 20 : ℝ) * (2 * alpha * ‖p0‖ ^ 4) =
            (9 / 40 : ℝ) * alpha * (4 / 3 - alpha) * ‖p0‖ ^ 4 := by ring
        rw [this]; exact mul_pos (mul_pos (mul_pos (by norm_num) had) (by linarith))
          (pow_pos hbm 4)
      have hat : alpha ^ 2 * t ^ 2 = 1 := by
        dsimp only [alpha]; rw [← mul_pow, one_div_mul_cancel haq.ne', one_pow]
      have hlo : (3 / 32 : ℝ) * frobNormSq Q < ‖p0‖ ^ 4 := by
        rw [hfQ]
        have hlt1 : (9 / 16 : ℝ) * alpha ^ 2 < 1 := by
          linarith only [hat, mul_lt_mul_of_pos_right hdu (sq_pos_of_pos had)]
        linarith only [mul_lt_mul_of_pos_right hlt1 (pow_pos hbm 4)]
      have hhi : ‖p0‖ ^ 4 < kappa * frobNormSq Q := by
        rw [hfQ]
        have hgt1 : 1 < 6 * kappa * alpha ^ 2 := by
          linarith only [hat, mul_lt_mul_of_pos_right hdQ (sq_pos_of_pos had)]
        linarith only [mul_lt_mul_of_pos_right hgt1 (pow_pos hbm 4)]
      exact ⟨Q, hQne, hsym, htr, hrep, hlo, hhi⟩
    · let lam : ℝ := t / (1 + t)
      have h1t : 0 < 1 + t := by linarith only [haq]
      have hha : (3 / 7 : ℝ) < lam := by dsimp only [lam]; rw [lt_div_iff₀ h1t]; linarith only [hgi]
      have hhv : lam < 1 := by dsimp only [lam]; rw [div_lt_iff₀ h1t]; linarith only [haq]
      have hrat : lam ^ 2 / (6 * (1 - lam) ^ 2) = t ^ 2 / 6 := by
        have h1l : 1 - lam = (1 + t)⁻¹ := by
          dsimp only [lam]; rw [div_eq_mul_inv,
            show 1 - t * (1 + t)⁻¹ = (1 + t) * (1 + t)⁻¹ - t * (1 + t)⁻¹ by
              rw [mc0 h1t.ne']]; ring
        rw [h1l]; dsimp only [lam]
        simp only [div_eq_mul_inv, mul_pow, mul_inv, ← inv_pow, inv_inv]
        trans ((1 + t) * (1 + t)⁻¹) ^ 2 * (t ^ 2 * 6⁻¹)
        · ring
        · rw [mc0 h1t.ne', one_pow, one_mul]
      have hc3p : 0 < paintedBallC3 lam := by
        simp only [paintedBallC3]
        exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))
          (by linarith)) (by linarith)
      exact ⟨lam, hha, hhv, hc3p, by rw [hrat]; linarith, by rw [hrat]; linarith⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### 6: Eccentric-core spray-painted ball phase transition and `lambda_* = 3/7` -/
private noncomputable def sr6 (a : Fin 7 → ℝ) (eps : ℝ) : ℝ :=
  a 0 + a 1 * eps + a 2 * eps ^ 2 + a 3 * eps ^ 3 + a 4 * eps ^ 4 + a 5 * eps ^ 5 + a 6 * eps ^ 6
private lemma s6_add (a b : Fin 7 → ℝ) (e : ℝ) :
    sr6 (fun k => a k + b k) e = sr6 a e + sr6 b e := by
  dsimp only [sr6]; simp only [add_mul]; abel
private lemma s6_sub (a b : Fin 7 → ℝ) (e : ℝ) :
    sr6 (fun k => a k - b k) e = sr6 a e - sr6 b e := by
  dsimp only [sr6]; simp only [sub_mul]; abel
private lemma s6_cm (c : ℝ) (a : Fin 7 → ℝ) (e : ℝ) :
    sr6 (fun k => c * a k) e = c * sr6 a e := by
  dsimp only [sr6]; simp only [mul_add, mul_assoc]
private lemma s6_e0 (c e : ℝ) : sr6 (fun k => if k = 0 then c else 0) e = c := by
  dsimp only [sr6]; simp only [isValue, reduceEq, ↓reduceIte, zero_mul, add_zero]
private lemma s6_i0 (c : ℝ) (a : Fin 7 → ℝ) (e : ℝ) :
    sr6 (fun k => if k = 0 then c else a k) e = c - a 0 + sr6 a e := by
  dsimp only [sr6]; simp only [isValue, reduceEq, ↓reduceIte]; abel
private noncomputable def s6M (a b : Fin 7 → ℝ) : Fin 7 → ℝ := ![a 0 * b 0,
    a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 1 * b 1 + a 2 * b 0,
    a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0,
    a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0,
    a 0 * b 5 + a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1 + a 5 * b 0,
    a 0 * b 6 + a 1 * b 5 + a 2 * b 4 + a 3 * b 3 + a 4 * b 2 + a 5 * b 1 + a 6 * b 0]
private def s6P (x eps C E : ℝ) (a : Fin 7 → ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ E ∧ (∀ k : Fin 7, |a k| ≤ C * 4 ^ (k : ℕ)) ∧ |x - sr6 a eps| ≤ E * eps ^ 7
private lemma s6_abs {a : Fin 7 → ℝ} {C eps : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k : Fin 7, |a k| ≤ C * 4 ^ (k : ℕ)) (he0 : 0 ≤ eps) (he1 : eps ≤ 1 / 16) :
    |sr6 a eps| ≤ 2 * C ∧ (a 0 = 0 → |sr6 a eps| ≤ 6 * C * eps) := by
  have hk : ∀ k : Fin 7, |a k * eps ^ (k : ℕ)| ≤ C * (4 * eps) ^ (k : ℕ) := fun k => by
    rw [abs_mul, abs_of_nonneg (pnn he0 _)]
    exact (mlr (ha k) (pnn he0 _)).trans_eq (by ring)
  have hu : 4 * eps ≤ 1 / 4 := by linarith
  have hu0 : 0 ≤ 4 * eps := by linarith
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3
  have h4 := hk 4; have h5 := hk 5; have h6 := hk 6
  simp only [val_zero, val_one, val_two, pow_zero, pow_one, mul_one] at h0 h1 h2
  have h4e : 4 * eps ≤ 1 / 4 := by linarith
  have pp (k : ℕ) : (4 * eps) ^ (k + 1) ≤ (1 / 4 : ℝ) ^ k * (4 * eps) := by
    rw [pow_succ]
    exact mlr (pl0 (by linarith) h4e k) (by linarith)
  have p2 : (4 * eps) ^ 2 ≤ (1 / 4 : ℝ) * (4 * eps) := (pp 1).trans_eq (by ring)
  have p3 : (4 * eps) ^ 3 ≤ (1 / 16 : ℝ) * (4 * eps) := (pp 2).trans_eq (by ring)
  have p4 : (4 * eps) ^ 4 ≤ (1 / 64 : ℝ) * (4 * eps) := (pp 3).trans_eq (by ring)
  have p5 : (4 * eps) ^ 5 ≤ (1 / 256 : ℝ) * (4 * eps) := (pp 4).trans_eq (by ring)
  have p6 : (4 * eps) ^ 6 ≤ (1 / 1024 : ℝ) * (4 * eps) := (pp 5).trans_eq (by ring)
  have htri : |sr6 a eps| ≤ |a 0| + |a 1 * eps| + |a 2 * eps ^ 2| + |a 3 * eps ^ 3| +
      |a 4 * eps ^ 4| + |a 5 * eps ^ 5| + |a 6 * eps ^ 6| := by
    dsimp only [sr6]; exact ab7 _ _ _ _ _ _ _
  change |a 1 * eps| ≤ C * (4 * eps) at h1; change |a 2 * eps ^ 2| ≤ C * (4 * eps) ^ 2 at h2
  change |a 3 * eps ^ 3| ≤ C * (4 * eps) ^ 3 at h3; change |a 4 * eps ^ 4| ≤ C * (4 * eps) ^ 4 at h4
  change |a 5 * eps ^ 5| ≤ C * (4 * eps) ^ 5 at h5; change |a 6 * eps ^ 6| ≤ C * (4 * eps) ^ 6 at h6
  have htail : |a 1 * eps| + |a 2 * eps ^ 2| + |a 3 * eps ^ 3| + |a 4 * eps ^ 4| +
      |a 5 * eps ^ 5| + |a 6 * eps ^ 6| ≤ (4 / 3 : ℝ) * C * (4 * eps) := by
    have qk {c x : ℝ} (hx : x ≤ c * (4 * eps)) : C * x ≤ c * (C * (4 * eps)) :=
      (mll hx hC).trans_eq (by ring)
    linarith only [h1, h2, h3, h4, h5, h6, qk p2, qk p3, qk p4, qk p5, qk p6, mnn hC he0]
  have hCe : C * (4 * eps) ≤ C * (1 / 4) := mll (by linarith) hC
  refine ⟨by linarith [mnn hC he0], fun ha0 => by
    simp only [ha0, abs_zero, zero_add] at htri; linarith [mnn hC he0]⟩
private lemma s6Ap_mul {x y eps CA EA CB EB : ℝ} {a b : Fin 7 → ℝ}
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1 / 16)
    (hx : s6P x eps CA EA a) (hy : s6P y eps CB EB b) :
    s6P (x * y) eps (7 * CA * CB)
      (EA * (2 * CB + EB / 16 ^ 7) + 2 * CA * EB + 200000 * CA * CB) (s6M a b) := by
  obtain ⟨hCA, hEA, ha, hxe⟩ := hx; obtain ⟨hCB, hEB, hb, hye⟩ := hy
  have hterm : ∀ i j : Fin 7, |a i * b j| ≤ CA * CB * 4 ^ ((i : ℕ) + (j : ℕ)) := fun i j => by
    rw [abs_mul]
    exact (mul_le_mul (ha i) (hb j) (ann _) (by positivity)).trans_eq (by rw [pow_add]; ring)
  have hcoeff : ∀ k : Fin 7, |s6M a b k| ≤ (7 * CA * CB) * 4 ^ (k : ℕ) := by
    have tk (i j k : Fin 7) (h : (i : ℕ) + (j : ℕ) = (k : ℕ)) :
        |a i * b j| ≤ 1 * (CA * CB * 4 ^ (k : ℕ)) := by
      rw [one_mul, ← h]; exact hterm i j
    have wk7 {c s : ℝ} (k : Fin 7) (hs : |s| ≤ c * (CA * CB * 4 ^ (k : ℕ))) (hc : c ≤ 7) :
        |s| ≤ (7 * CA * CB) * 4 ^ (k : ℕ) :=
      hs.trans ((mlr hc
        (mnn (mnn hCA hCB) (pnn (n0 4) _))).trans_eq (by ring))
    intro k; fin_cases k
    · exact wk7 0 (tk 0 0 0 rfl) (by norm_num)
    · exact wk7 1 (abAU (tk 0 1 1 rfl) (tk 1 0 1 rfl)) (by norm_num)
    · exact wk7 2 (abAU (abAU (tk 0 2 2 rfl) (tk 1 1 2 rfl)) (tk 2 0 2 rfl)) (by norm_num)
    · exact wk7 3 (abAU (abAU (abAU (tk 0 3 3 rfl) (tk 1 2 3 rfl)) (tk 2 1 3 rfl))
        (tk 3 0 3 rfl)) (by norm_num)
    · exact wk7 4 (abAU (abAU (abAU (abAU (tk 0 4 4 rfl) (tk 1 3 4 rfl)) (tk 2 2 4 rfl))
        (tk 3 1 4 rfl)) (tk 4 0 4 rfl)) (by norm_num)
    · exact wk7 5 (abAU (abAU (abAU (abAU (abAU (tk 0 5 5 rfl) (tk 1 4 5 rfl))
        (tk 2 3 5 rfl)) (tk 3 2 5 rfl)) (tk 4 1 5 rfl)) (tk 5 0 5 rfl)) (by norm_num)
    · exact wk7 6 (abAU (abAU (abAU (abAU (abAU (abAU (tk 0 6 6 rfl) (tk 1 5 6 rfl))
        (tk 2 4 6 rfl)) (tk 3 3 6 rfl)) (tk 4 2 6 rfl)) (tk 5 1 6 rfl))
        (tk 6 0 6 rfl)) (by norm_num)
  have htail : |sr6 a eps * sr6 b eps - sr6 (s6M a b) eps| ≤ 200000 * CA * CB * eps ^ 7 := by
    have hsum : sr6 a eps * sr6 b eps - sr6 (s6M a b) eps =
        ∑ ij ∈ (Finset.univ : Finset (Fin 7 × Fin 7)).filter
          (fun ij => 7 ≤ (ij.1 : ℕ) + (ij.2 : ℕ)),
          a ij.1 * b ij.2 * eps ^ ((ij.1 : ℕ) + (ij.2 : ℕ)) := by
      have hs6 (f : Fin 7 → ℝ) : sr6 f eps = ∑ i : Fin 7, f i * eps ^ (i : ℕ) := by
        simp only [Fin.sum_univ_seven, isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
          pow_zero, pow_one, mul_one, sr6]
      have hpr : sr6 a eps * sr6 b eps =
          ∑ ij : Fin 7 × Fin 7, a ij.1 * b ij.2 * eps ^ ((ij.1 : ℕ) + (ij.2 : ℕ)) := by
        rw [hs6 a, hs6 b, sum_mul, Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_; rw [mul_sum]
        exact sum_congr rfl fun j _ => by rw [pow_add]; ring
      have hlo : (∑ ij ∈ (Finset.univ : Finset (Fin 7 × Fin 7)).filter
          (fun ij => ¬7 ≤ (ij.1 : ℕ) + (ij.2 : ℕ)),
          a ij.1 * b ij.2 * eps ^ ((ij.1 : ℕ) + (ij.2 : ℕ))) = sr6 (s6M a b) eps := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        dsimp only [sr6, s6M, isValue, cons_val_zero, cons_val_one, cons_val]
        simp_rw [Fin.sum_univ_seven, Fin.coe_ofNat_eq_mod]
        norm_num only [Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff, not_true_eq_false,
          not_false_eq_true, if_true, if_false, add_zero, zero_add, pow_zero, pow_one, mul_one]
        simp_rw [add_mul]; abel
      rw [hpr, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ij : Fin 7 × Fin 7 => 7 ≤ (ij.1 : ℕ) + (ij.2 : ℕ)), hlo, add_sub_cancel_right]
    rw [hsum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have heach : ∀ ij ∈ (Finset.univ : Finset (Fin 7 × Fin 7)).filter
        (fun ij => 7 ≤ (ij.1 : ℕ) + (ij.2 : ℕ)),
        |a ij.1 * b ij.2 * eps ^ ((ij.1 : ℕ) + (ij.2 : ℕ))| ≤
        (4 ^ 7 : ℝ) * CA * CB * eps ^ 7 * (1 / 4 : ℝ) ^ ((ij.1 : ℕ) + (ij.2 : ℕ) - 7) := by
      intro ij hij; have h7 : 7 ≤ (ij.1 : ℕ) + (ij.2 : ℕ) := (Finset.mem_filter.mp hij).2
      rw [abs_mul, abs_of_nonneg (pnn he0 _)]
      calc |a ij.1 * b ij.2| * eps ^ ((ij.1 : ℕ) + (ij.2 : ℕ))
          ≤ CA * CB * (4 * eps) ^ ((ij.1 : ℕ) + (ij.2 : ℕ)) :=
            (mlr (hterm ij.1 ij.2) (pnn he0 _)).trans_eq (by ring)
        _ = (4 ^ 7 : ℝ) * CA * CB * eps ^ 7 * (4 * eps) ^ ((ij.1 : ℕ) + (ij.2 : ℕ) - 7) := by
            conv_lhs => rw [show (ij.1 : ℕ) + (ij.2 : ℕ) = 7 + ((ij.1 : ℕ) + (ij.2 : ℕ) - 7) by
              omega, pow_add]
            ring
        _ ≤ (4 ^ 7 : ℝ) * CA * CB * eps ^ 7 * (1 / 4 : ℝ) ^ ((ij.1 : ℕ) + (ij.2 : ℕ) - 7) :=
            mll (pl0 (by linarith) (by linarith) _)
              (by positivity)
    refine (Finset.sum_le_sum heach).trans ?_
    rw [← mul_sum]
    let S := (Finset.univ : Finset (Fin 7 × Fin 7)).filter fun ij => 7 ≤ (ij.1 : ℕ) + (ij.2 : ℕ)
    have hcard : (∑ ij ∈ S, (1 / 4 : ℝ) ^ ((ij.1 : ℕ) + (ij.2 : ℕ) - 7)) ≤ 12 := by
      refine (Finset.sum_le_sum fun ij hij =>
        (show _ ≤ if (ij.1 : ℕ) + (ij.2 : ℕ) = 7 then (1 : ℝ) else 1 / 4 from ?_)).trans ?_
      · split_ifs with h
        · rw [h, Nat.sub_self, pow_zero]
        · have h7 := (Finset.mem_filter.mp hij).2
          exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (show 1 ≤ (ij.1 : ℕ) + (ij.2 : ℕ) - 7 by omega)).trans_eq (pow_one _)
      · have hc1 : (S.filter fun ij => (ij.1 : ℕ) + (ij.2 : ℕ) = 7).card ≤ 6 :=
          (Finset.card_le_card_of_injOn (fun ij : Fin 7 × Fin 7 => (⟨ij.1 - 1, by omega⟩ : Fin 6))
            (fun _ _ => Finset.mem_univ _) fun a ha b hb h => by
              have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2
              have hv := congr_arg Fin.val h; dsimp only at hv
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))).trans_eq
            (Fintype.card_fin 6)
        have hc2 : (S.filter fun ij => ¬((ij.1 : ℕ) + (ij.2 : ℕ) = 7)).card ≤ 24 :=
          (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 5 × Fin 5)).erase (0, 0))
            (fun ij => (⟨ij.1 - 2, by omega⟩, ⟨ij.2 - 2, by omega⟩))
            (fun a ha => by
              obtain ⟨haS, hne⟩ := Finset.mem_filter.mp ha
              have h7 := (Finset.mem_filter.mp haS).2
              refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩
              have e1 := congr_arg (fun p : Fin 5 × Fin 5 => (p.1 : ℕ)) h0
              have e2 := congr_arg (fun p : Fin 5 × Fin 5 => (p.2 : ℕ)) h0
              dsimp only [val_zero] at e1 e2; omega)
            fun a ha b hb h => by
              obtain ⟨haS, hna⟩ := Finset.mem_filter.mp ha
              obtain ⟨hbS, hnb⟩ := Finset.mem_filter.mp hb
              have h7a := (Finset.mem_filter.mp haS).2; have h7b := (Finset.mem_filter.mp hbS).2
              have e1 := congr_arg (fun p : Fin 5 × Fin 5 => (p.1 : ℕ)) h
              have e2 := congr_arg (fun p : Fin 5 × Fin 5 => (p.2 : ℕ)) h
              dsimp only at e1 e2
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))).trans (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_prod, Fintype.card_fin])
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have r1 : ((S.filter fun ij => (ij.1 : ℕ) + (ij.2 : ℕ) = 7).card : ℝ) ≤ 6 := by
          exact_mod_cast hc1
        have r2 : ((S.filter fun ij => ¬((ij.1 : ℕ) + (ij.2 : ℕ) = 7)).card : ℝ) ≤ 24 := by
          exact_mod_cast hc2
        linarith only [r1, r2]
    have hnn7 : 0 ≤ CA * CB * eps ^ 7 := mnn (mnn hCA hCB) (pnn he0 7)
    refine (mll hcard
      ((mnn (pnn (n0 4) 7) hnn7).trans_eq (by ring))).trans ?_
    rw [show (4 ^ 7 : ℝ) * CA * CB * eps ^ 7 * 12 = 196608 * (CA * CB * eps ^ 7) by ring,
      show 200000 * CA * CB * eps ^ 7 = 200000 * (CA * CB * eps ^ 7) by ring]
    exact mlr (by norm_num) hnn7
  have hsa : |sr6 a eps| ≤ 2 * CA := (s6_abs hCA ha he0 he1).1
  have hsb : |sr6 b eps| ≤ 2 * CB := (s6_abs hCB hb he0 he1).1
  have hgI : |y| ≤ 2 * CB + EB / 16 ^ 7 := by
    have h1 : |y| ≤ |y - sr6 b eps| + |sr6 b eps| := by
      simpa only [sub_zero] using abs_sub_le y (sr6 b eps) 0
    have h2 : eps ^ 7 ≤ (1 : ℝ) / 16 ^ 7 := (pl0 he0 he1 7).trans_eq (by norm_num)
    have h4 : EB * eps ^ 7 ≤ EB / 16 ^ 7 := (mll h2 hEB).trans_eq (by ring)
    linarith only [h1, hye, hsb, h4]
  have h2CB : 0 ≤ 2 * CB + EB / 16 ^ 7 :=
    add_nonneg (mnn zero_le_two hCB) (div_nonneg hEB (pnn (n0 16) 7))
  refine ⟨mnn (mnn (n0 7) hCA) hCB,
    add_nonneg (add_nonneg (mnn hEA h2CB) (mnn (mnn zero_le_two hCA) hEB))
      (mnn (mnn (n0 200000) hCA) hCB), hcoeff, ?_⟩
  rw [show x * y - sr6 (s6M a b) eps = (x - sr6 a eps) * y +
    sr6 a eps * (y - sr6 b eps) + (sr6 a eps * sr6 b eps - sr6 (s6M a b) eps) by ring]
  refine (ab3 _ _ _).trans ?_; rw [abs_mul, abs_mul]
  have m1 := (mul_le_mul hxe hgI (ann _)
    (mnn hEA (pnn he0 7))).trans_eq (by ring :
      EA * eps ^ 7 * (2 * CB + EB / 16 ^ 7) = EA * (2 * CB + EB / 16 ^ 7) * eps ^ 7)
  have m2 := (mul_le_mul hsa hye (ann _)
    (mnn zero_le_two hCA)).trans_eq (by ring :
      2 * CA * (EB * eps ^ 7) = 2 * CA * EB * eps ^ 7)
  exact (add_le_add (add_le_add m1 m2) htail).trans_eq (by ring)
private noncomputable def lgA (t : ℝ) : Fin 7 → ℝ :=
  ![1, -2 * t, -3 / 2 + 9 / 2 * t ^ 2, 6 * t - 10 * t ^ 3,
    15 / 8 - 75 / 4 * t ^ 2 + 175 / 8 * t ^ 4, -45 / 4 * t + 105 / 2 * t ^ 3 - 189 / 4 * t ^ 5,
    -35 / 16 + 735 / 16 * t ^ 2 - 2205 / 16 * t ^ 4 + 1617 / 16 * t ^ 6]
private noncomputable def chB (t : ℝ) : Fin 7 → ℝ :=
  ![1, -4 * t, -2 + 12 * t ^ 2, 12 * t - 32 * t ^ 3,
    3 - 48 * t ^ 2 + 80 * t ^ 4, -24 * t + 160 * t ^ 3 - 192 * t ^ 5,
    -4 + 120 * t ^ 2 - 480 * t ^ 4 + 448 * t ^ 6]
private noncomputable def pbUp (lam t : ℝ) : Fin 7 → ℝ :=
  fun k => if k = 0 then 1 else lam * lgA t k
private noncomputable def pbW (lam t : ℝ) : Fin 7 → ℝ :=
  fun k => if k = 0 then 0 else 2 * lam * (1 - lam) * lgA t k + lam ^ 2 * chB t k
private noncomputable def pbH (lam t : ℝ) : Fin 7 → ℝ :=
  let w1 := pbW lam t
  let w2 := s6M w1 w1; let w3 := s6M w2 w1; let w4 := s6M w3 w1; let w5 := s6M w4 w1
  let w6 := s6M w5 w1
  fun k => (if k = 0 then (1 : ℝ) else 0) - (3 / 4 : ℝ) * w1 k + (21 / 32 : ℝ) * w2 k -
    (77 / 128 : ℝ) * w3 k + (1155 / 2048 : ℝ) * w4 k - (4389 / 8192 : ℝ) * w5 k +
    (33649 / 65536 : ℝ) * w6 k
private noncomputable def pSr (lam t : ℝ) : Fin 7 → ℝ :=
  fun k => s6M (pbUp lam t) (pbH lam t) k - if k = 0 then 1 else 0
private lemma pb_ap6 {lam eps t : ℝ}
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (he0 : 0 ≤ eps) (he1 : eps ≤ 1 / 16) (ht : |t| ≤ 1) :
    let w := 2 * eps * t + eps ^ 2; let q := 1 / ((1 + w) * sqrt (1 + w))
    let upar := 1 - lam + lam * ((1 + eps * t) * q)
    let W := 2 * lam * (1 - lam) * ((1 + eps * t) * q - 1) + lam ^ 2 * (1 / (1 + w) ^ 2 - 1)
    0 < 1 + w ∧ 0 < 1 + W ∧
    |upar / (sqrt (1 + W) * sqrt (sqrt (1 + W))) - 1 -
        sr6 (pSr lam t) eps| ≤ 200000000000 * eps ^ 7 := by
  intro w q upar W
  have htp : ∀ n : ℕ, |t ^ n| ≤ 1 := fun n => by
    rw [abs_pow]; exact pow_le_one₀ (ann t) ht
  have ht1 := htp 1; have ht2 := htp 2; have ht3 := htp 3
  have ht4 := htp 4; have ht5 := htp 5; have ht6 := htp 6; have ht7 := htp 7
  simp only [pow_one] at ht1
  have hbO : |w| ≤ 3 * eps := (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul, abs_of_pos (zero_lt_two' ℝ), abs_of_nonneg he0,
      abs_of_nonneg (s0n eps), sq]
    exact (add_le_add (mul_le_of_le_one_right (mnn (n0 2) he0) ht)
      (mul_le_of_le_one_right he0 (he1.trans (by norm_num)))).trans_eq (by ring))
  have hal : |w| ≤ 1 / 2 := hbO.trans (by linarith only [he1])
  have haD : 0 < 1 + w := by linarith only [(abs_le.mp hal).1]
  have hw7 : |w| ^ 7 ≤ (3 ^ 7 : ℝ) * eps ^ 7 :=
    (pl0 (ann w) hbO 7).trans_eq (by ring)
  have hlgC : ∀ k : Fin 7, |lgA t k| ≤ 1 * 4 ^ (k : ℕ)
    | ⟨0, _⟩ => by dsimp only [lgA]; norm_num
    | ⟨1, _⟩ => (ab1 _ ht1).trans (by norm_num)
    | ⟨2, _⟩ => (abA le_rfl (ab1 _ ht2)).trans (by norm_num)
    | ⟨3, _⟩ => (abS (ab1 _ ht1) (ab1 _ ht3)).trans (by norm_num)
    | ⟨4, _⟩ => (abA (abS le_rfl (ab1 _ ht2)) (ab1 _ ht4)).trans (by norm_num)
    | ⟨5, _⟩ => (abS (abA (ab1 _ ht1) (ab1 _ ht3)) (ab1 _ ht5)).trans (by norm_num)
    | ⟨6, _⟩ => (abA (abS (abA le_rfl (ab1 _ ht2)) (ab1 _ ht4)) (ab1 _ ht6)).trans (by norm_num)
  have hchC : ∀ k : Fin 7, |chB t k| ≤ 1 * 4 ^ (k : ℕ)
    | ⟨0, _⟩ => by dsimp only [chB]; norm_num
    | ⟨1, _⟩ => (ab1 _ ht1).trans (by norm_num)
    | ⟨2, _⟩ => (abA le_rfl (ab1 _ ht2)).trans (by norm_num)
    | ⟨3, _⟩ => (abS (ab1 _ ht1) (ab1 _ ht3)).trans (by norm_num)
    | ⟨4, _⟩ => (abA (abS le_rfl (ab1 _ ht2)) (ab1 _ ht4)).trans (by norm_num)
    | ⟨5, _⟩ => (abS (abA (ab1 _ ht1) (ab1 _ ht3)) (ab1 _ ht5)).trans (by norm_num)
    | ⟨6, _⟩ => (abA (abS (abA le_rfl (ab1 _ ht2)) (ab1 _ ht4)) (ab1 _ ht6)).trans (by norm_num)
  have he_1 : eps ≤ 1 := he1.trans (by norm_num)
  have step {A B CA CB : ℝ} (hA : |A| ≤ CA) (hB : |B| ≤ CB) :
      |A + eps * B| ≤ CA + CB := (abs_add_le _ _).trans (add_le_add hA (by
    rw [abs_mul, abs_of_nonneg he0]
    exact (mul_le_mul he_1 hB (ann _) zero_le_one).trans_eq (one_mul CB)))
  have he7 : 0 ≤ eps ^ 7 := pnn he0 7
  have hlgAp : s6P ((1 + eps * t) * q) eps 1 600000 (lgA t) := by
    refine ⟨zero_le_one, n0 _, hlgC, ?_⟩
    have h1 : |(1 + eps * t) * (q - qP6 w)| ≤ 560000 * eps ^ 7 := by
      rw [abs_mul]
      have h1a : |1 + eps * t| ≤ 2 := (abs_add_le _ _).trans (by
        rw [abs_one, abs_mul, abs_of_nonneg he0]
        linarith only [he1, mll ht he0])
      have h1b := (inv32_q6 hal).trans (mll hw7 (n0 _))
      exact (mul_le_mul h1a h1b (ann _) zero_le_two).trans (by linarith only [he7])
    have h2 : |(1 + eps * t) * qP6 w - sr6 (lgA t) eps| ≤ 4000 * eps ^ 7 := by
      let d0 : ℝ := 35 / 2 * t - 315 / 2 * t ^ 3 + 693 / 2 * t ^ 5 + 3003 / 16 * t ^ 7
      let d1 : ℝ := 315 / 128 - 2835 / 32 * t ^ 2 + 31185 / 64 * t ^ 4 + 9009 / 16 * t ^ 6
      let d2 : ℝ := -1575 / 64 * t + 5775 / 16 * t ^ 3 + 45045 / 64 * t ^ 5
      let d3 : ℝ := -693 / 256 + 38115 / 256 * t ^ 2 + 15015 / 32 * t ^ 4
      let d4 : ℝ := 2079 / 64 * t + 45045 / 256 * t ^ 3
      let d5 : ℝ := 3003 / 1024 + 9009 / 256 * t ^ 2; let d6 : ℝ := 3003 / 1024 * t
      have hid : (1 + eps * t) * qP6 w - sr6 (lgA t) eps = eps ^ 7 *
          (d0 + eps * (d1 + eps * (d2 + eps * (d3 + eps * (d4 + eps * (d5 + eps * d6)))))) := by
        dsimp only [qP6, qP4, sr6, lgA, w, d0, d1, d2, d3, d4, d5, d6]; simp only [isValue,
          cons_val_zero, cons_val_one, cons_val]; ring
      have b0 : |d0| ≤ 710 :=
        (abA (abA (abS (ab1 _ ht1) (ab1 _ ht3)) (ab1 _ ht5)) (ab1 _ ht7)).trans (by norm_num)
      have b1 : |d1| ≤ 1142 :=
        (abA (abA (abS le_rfl (ab1 _ ht2)) (ab1 _ ht4)) (ab1 _ ht6)).trans (by norm_num)
      have b2 : |d2| ≤ 1090 := (abA (abA (ab1 _ ht1) (ab1 _ ht3)) (ab1 _ ht5)).trans (by norm_num)
      have b3 : |d3| ≤ 621 := (abA (abA le_rfl (ab1 _ ht2)) (ab1 _ ht4)).trans (by norm_num)
      have b4 : |d4| ≤ 209 := (abA (ab1 _ ht1) (ab1 _ ht3)).trans (by norm_num)
      have b5 : |d5| ≤ 39 := (abA le_rfl (ab1 _ ht2)).trans (by norm_num)
      have b6 : |d6| ≤ 3 := (ab1 _ ht1).trans (by norm_num)
      rw [hid, abs_mul, abs_of_nonneg he7, mul_comm]; exact mlr
        ((step b0 (step b1 (step b2 (step b3 (step b4 (step b5 b6)))))).trans (by norm_num)) he7
    rw [show (1 + eps * t) * q - sr6 (lgA t) eps =
      (1 + eps * t) * (q - qP6 w) + ((1 + eps * t) * qP6 w - sr6 (lgA t) eps) by ring]
    exact (abAU h1 h2).trans (mlr (by norm_num) he7)
  have hchAp : s6P (1 / (1 + w) ^ 2) eps 1 120000 (chB t) := by
    refine ⟨zero_le_one, n0 _, hchC, ?_⟩
    have h1 : |1 / (1 + w) ^ 2 - iP6 w| ≤ 105000 * eps ^ 7 := (inv2_i6 hal).trans
        ((mll hw7 (n0 _)).trans (by linarith only [he7]))
    have h2 : |iP6 w - sr6 (chB t) eps| ≤ 6000 * eps ^ 7 := by
      let e0 : ℝ := 40 * t - 480 * t ^ 3 + 1344 * t ^ 5
      let e1 : ℝ := 5 - 240 * t ^ 2 + 1680 * t ^ 4; let e2 : ℝ := -60 * t + 1120 * t ^ 3
      let e3 : ℝ := -6 + 420 * t ^ 2; let e4 : ℝ := 84 * t
      have hid : iP6 w - sr6 (chB t) eps = eps ^ 7 *
          (e0 + eps * (e1 + eps * (e2 + eps * (e3 + eps * (e4 + eps * 7))))) := by
        dsimp only [iP6, sr6, chB, w, e0, e1, e2, e3, e4]; simp only [isValue,
          cons_val_zero, cons_val_one, cons_val]; ring
      have b0 : |e0| ≤ 1864 := (abA (abS (ab1 _ ht1) (ab1 _ ht3)) (ab1 _ ht5)).trans (by norm_num)
      have b1 : |e1| ≤ 1925 := (abA (abS le_rfl (ab1 _ ht2)) (ab1 _ ht4)).trans (by norm_num)
      have b2 : |e2| ≤ 1180 := (abA (ab1 _ ht1) (ab1 _ ht3)).trans (by norm_num)
      have b3 : |e3| ≤ 426 := (abA le_rfl (ab1 _ ht2)).trans (by norm_num)
      have b4 : |e4| ≤ 84 := (ab1 _ ht1).trans (by norm_num)
      have b5 : |(7 : ℝ)| ≤ 7 := by norm_num
      rw [hid, abs_mul, abs_of_nonneg he7, mul_comm]; exact mlr
        ((step b0 (step b1 (step b2 (step b3 (step b4 b5))))).trans (by norm_num)) he7
    rw [show 1 / (1 + w) ^ 2 - sr6 (chB t) eps =
      (1 / (1 + w) ^ 2 - iP6 w) + (iP6 w - sr6 (chB t) eps) by ring]
    exact (abAU h1 h2).trans (mlr (by norm_num) he7)
  have hupAp : s6P upar eps 1 600000 (pbUp lam t) := by
    refine ⟨zero_le_one, n0 _, fun k => ?_, ?_⟩
    · by_cases hk0 : k = 0
      · subst hk0; simp only [pbUp, ↓reduceIte, val_zero, pow_zero, abs_one, mul_one, le_rfl]
      · simp only [pbUp, hk0, ↓reduceIte, abs_mul, abs_of_nonneg hl0]
        exact (mll (hlgC k) hl0).trans
          (by simpa only [one_mul] using mlr hl1 (pnn (n0 4) _))
    · have hid : upar - sr6 (pbUp lam t) eps = lam * ((1 + eps * t) * q - sr6 (lgA t) eps) := by
        dsimp only [upar]; unfold pbUp; rw [s6_i0, s6_cm, show lgA t 0 = 1 from rfl]; ring
      rw [hid, abs_mul, abs_of_nonneg hl0]; exact (mll hlgAp.2.2.2 hl0).trans
        ((mlr hl1 (mnn (n0 600000) he7)).trans_eq (one_mul _))
  have hgr : 2 * lam * (1 - lam) + lam ^ 2 ≤ 1 := by linarith only [s0n (1 - lam)]
  have hl_1 : 0 ≤ 2 * lam * (1 - lam) := mnn (mnn zero_le_two hl0) (sub_nonneg.mpr hl1)
  have haF : s6P W eps 1 600000 (pbW lam t) := by
    refine ⟨zero_le_one, n0 _, fun k => ?_, ?_⟩
    · by_cases hk0 : k = 0
      · subst hk0; simp only [pbW, ↓reduceIte, abs_zero, val_zero, pow_zero, mul_one, zero_le_one]
      · simp only [pbW, hk0, ↓reduceIte]; refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hl_1, abs_mul, abs_of_nonneg (s0n lam)]
        calc 2 * lam * (1 - lam) * |lgA t k| + lam ^ 2 * |chB t k|
            ≤ (2 * lam * (1 - lam) + lam ^ 2) * (1 * 4 ^ (k : ℕ)) := by
              rw [add_mul]; exact add_le_add (mll (hlgC k) hl_1) (mll (hchC k) (s0n lam))
          _ ≤ 1 * 4 ^ (k : ℕ) := by simpa only [one_mul] using mlr hgr (pnn (n0 4) _)
    · have hid : W - sr6 (pbW lam t) eps =
          2 * lam * (1 - lam) * ((1 + eps * t) * q - sr6 (lgA t) eps) +
          lam ^ 2 * (1 / (1 + w) ^ 2 - sr6 (chB t) eps) := by
        dsimp only [W]; unfold pbW; rw [s6_i0, s6_add, s6_cm, s6_cm,
          show lgA t 0 = 1 from rfl, show chB t 0 = 1 from rfl]; ring
      rw [hid]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hl_1, abs_mul, abs_of_nonneg (s0n lam)]
      have hc6 : |1 / (1 + w) ^ 2 - sr6 (chB t) eps| ≤ 600000 * eps ^ 7 :=
        hchAp.2.2.2.trans (mlr (by norm_num) he7)
      have e1 := mll hlgAp.2.2.2 hl_1
      have e2 := mll hc6 (s0n lam)
      have e3 := mlr hgr (mnn (n0 600000) he7)
      linarith only [e1, e2, e3]
  have hgA : |W| ≤ 7 * eps := by
    have hs := (s6_abs zero_le_one haF.2.2.1 he0 he1).2 (by simp only [pbW, ↓reduceIte])
    have h1 : |W| ≤ |W - sr6 (pbW lam t) eps| + |sr6 (pbW lam t) eps| := by
      simpa only [sub_add_cancel] using abs_add_le (W - sr6 (pbW lam t) eps) (sr6 (pbW lam t) eps)
    have h6 : eps ^ 6 ≤ (1 : ℝ) / 16777216 := (pl0 he0 he1 6).trans_eq (by norm_num)
    have h6' : 600000 * eps ^ 6 ≤ 1 := by linarith only [h6]
    have h2 : 600000 * eps ^ 7 ≤ eps :=
      (show 600000 * eps ^ 7 = (600000 * eps ^ 6) * eps by ring).trans_le
        ((mlr h6' he0).trans_eq (one_mul eps))
    linarith only [h1, h2, hs, haF.2.2.2]
  have hdj : |W| ≤ 1 / 2 := hgA.trans (by linarith only [he1])
  have hei : 0 < 1 + W := by linarith only [(abs_le.mp hdj).1]
  have wk {x C C' E E' : ℝ} {a : Fin 7 → ℝ} (h : s6P x eps C E a)
      (hC : C ≤ C') (hE : E ≤ E') : s6P x eps C' E' a :=
    ⟨h.1.trans hC, h.2.1.trans hE,
      fun k => (h.2.2.1 k).trans (mlr hC (pnn (n0 4) _)),
      h.2.2.2.trans (mlr hE (pnn he0 7))⟩
  have hgX : s6P (1 / (sqrt (1 + W) * sqrt (sqrt (1 + W)))) eps 11000 3300000000 (pbH lam t) := by
    have hch : ∀ (v : ℝ) (M : (Fin 7 → ℝ) → (Fin 7 → ℝ) → Fin 7 → ℝ) (a1 : Fin 7 → ℝ),
        |v| ≤ 7 * eps → |v| ≤ 1 / 2 →
        (∀ {x C E : ℝ} {a : Fin 7 → ℝ}, s6P x eps C E a →
          s6P (x * v) eps (7 * C) (21 / 10 * E + 1400000 * C) (M a a1)) →
        s6P v eps 1 600000 a1 →
        s6P (1 / (sqrt (1 + v) * sqrt (sqrt (1 + v)))) eps 11000 3300000000
          (fun k => (if k = 0 then (1 : ℝ) else 0) - (3 / 4 : ℝ) * a1 k +
            (21 / 32 : ℝ) * M a1 a1 k - (77 / 128 : ℝ) * M (M a1 a1) a1 k +
            (1155 / 2048 : ℝ) * M (M (M a1 a1) a1) a1 k -
            (4389 / 8192 : ℝ) * M (M (M (M a1 a1) a1) a1) a1 k +
            (33649 / 65536 : ℝ) * M (M (M (M (M a1 a1) a1) a1) a1) a1 k) := by
      intro v M a1 hv7 hv2 hm h1
      let a2 := M a1 a1; let a3 := M a2 a1; let a4 := M a3 a1; let a5 := M a4 a1; let a6 := M a5 a1
      have h2 : s6P (v ^ 2) eps 7 3000000 a2 := by
        rw [sq]; exact wk (hm h1) (by norm_num) (by norm_num)
      have h3 : s6P (v ^ 3) eps 49 20000000 a3 := by
        rw [pow_succ]; exact wk (hm h2) (by norm_num) (by norm_num)
      have h4 : s6P (v ^ 4) eps 343 120000000 a4 := by
        rw [pow_succ]; exact wk (hm h3) (by norm_num) (by norm_num)
      have h5 : s6P (v ^ 5) eps 2401 750000000 a5 := by
        rw [pow_succ]; exact wk (hm h4) (by norm_num) (by norm_num)
      have h6 : s6P (v ^ 6) eps 16807 5000000000 a6 := by
        rw [pow_succ]; exact wk (hm h5) (by norm_num) (by norm_num)
      refine ⟨n0 _, n0 _, fun k => ?_, ?_⟩
      · have c0 : |if k = 0 then (1 : ℝ) else 0| ≤ 1 * 4 ^ (k : ℕ) := by
          split_ifs with hk0
          · subst hk0; norm_num
          · rw [abs_zero, one_mul]; exact pnn (n0 4) _
        exact (abAU (abSU (abAU (abSU (abAU (abSU c0 (mQU (q0 3 4) (h1.2.2.1 k)))
          (mQU (q0 21 32) (h2.2.2.1 k))) (mQU (q0 77 128) (h3.2.2.1 k)))
          (mQU (q0 1155 2048) (h4.2.2.1 k))) (mQU (q0 4389 8192) (h5.2.2.1 k)))
          (mQU (q0 33649 65536) (h6.2.2.1 k))).trans
          (mlr (by norm_num) (pnn (n0 4) _))
      · have htr : |1 / (sqrt (1 + v) * sqrt (sqrt (1 + v))) - hP6 v| ≤ 160000000 * eps ^ 7 :=
          (inv34_h6 hv2).trans ((mll (pl0 (ann v) hv7 7) (n0 _)).trans
            (by rw [mul_pow, ← mul_assoc]; exact mlr (by norm_num) he7))
        let fH : Fin 7 → ℝ := fun k => (if k = 0 then (1 : ℝ) else 0) - (3 / 4 : ℝ) * a1 k +
          (21 / 32 : ℝ) * a2 k - (77 / 128 : ℝ) * a3 k + (1155 / 2048 : ℝ) * a4 k -
          (4389 / 8192 : ℝ) * a5 k + (33649 / 65536 : ℝ) * a6 k
        have hlin : hP6 v - sr6 fH eps =
            -(3 / 4 : ℝ) * (v - sr6 a1 eps) + (21 / 32 : ℝ) * (v ^ 2 - sr6 a2 eps) -
            (77 / 128 : ℝ) * (v ^ 3 - sr6 a3 eps) + (1155 / 2048 : ℝ) * (v ^ 4 - sr6 a4 eps) -
            (4389 / 8192 : ℝ) * (v ^ 5 - sr6 a5 eps) +
            (33649 / 65536 : ℝ) * (v ^ 6 - sr6 a6 eps) := by
          dsimp only [fH, hP6, hP4]
          rw [s6_add, s6_sub, s6_add, s6_sub, s6_add, s6_sub, s6_e0,
            s6_cm, s6_cm, s6_cm, s6_cm, s6_cm, s6_cm]; ring
        have hn1 : |-(3 / 4 : ℝ) * (v - sr6 a1 eps)| ≤ (3 / 4 * 600000) * eps ^ 7 := by
          rw [neg_mul, abs_neg]; exact mQU (q0 3 4) h1.2.2.2
        have hpoly : |hP6 v - sr6 fH eps| ≤ 3100000000 * eps ^ 7 := by
          rw [hlin]; exact (abAU (abSU (abAU (abSU (abAU hn1 (mQU (q0 21 32) h2.2.2.2))
            (mQU (q0 77 128) h3.2.2.2)) (mQU (q0 1155 2048) h4.2.2.2))
            (mQU (q0 4389 8192) h5.2.2.2)) (mQU (q0 33649 65536) h6.2.2.2)).trans
            (mlr (by norm_num) he7)
        exact ((congr_arg abs (sub_add_sub_cancel _ (hP6 v) _).symm).trans_le
          (abAU htr hpoly)).trans (mlr (by norm_num) he7)
    have hsm : ∀ {x C E : ℝ} {a : Fin 7 → ℝ}, s6P x eps C E a →
        s6P (x * W) eps (7 * C) (21 / 10 * E + 1400000 * C) (s6M a (pbW lam t)) := fun ha =>
      wk (s6Ap_mul he0 he1 ha haF) (le_of_eq (mul_one _))
        (by have hk : (2 : ℝ) * 1 + 600000 / 16 ^ 7 ≤ 21 / 10 := by norm_num
            linarith only [mll hk ha.2.1, ha.1])
    exact hch W s6M (pbW lam t) hgA hdj hsm haF
  have hprod := s6Ap_mul he0 he1 hupAp hgX; refine ⟨haD, hei, ?_⟩
  have hid (y z : ℝ) (p : Fin 7 → ℝ) :
      y / z - 1 - sr6 (fun k => p k - if k = 0 then 1 else 0) eps = y * (1 / z) - sr6 p eps := by
    rw [s6_sub, s6_e0, div_eq_mul_inv, one_div]; ring
  exact (congr_arg abs (hid upar _ (s6M (pbUp lam t) (pbH lam t)))).trans_le
    (hprod.2.2.2.trans (mlr (by norm_num) he7))
private lemma pbH_ev (lam t : ℝ) : pbH lam t 0 = 1 ∧ pbH lam t 1 = 3 * lam * t ∧
    pbH lam t 2 = (9 / 4 * lam - 3 / 4 * lam ^ 2) + (-27 / 4 * lam + 33 / 4 * lam ^ 2) * t ^ 2 ∧
    pbH lam t 3 = (-9 * lam + 63 / 4 * lam ^ 2 - 21 / 4 * lam ^ 3) * t +
      (15 * lam - 153 / 4 * lam ^ 2 + 91 / 4 * lam ^ 3) * t ^ 3 ∧
    pbH lam t 4 = (-45 / 16 * lam + 207 / 32 * lam ^ 2 - 63 / 16 * lam ^ 3 + 21 / 32 * lam ^ 4) +
      (225 / 8 * lam - 1449 / 16 * lam ^ 2 + 693 / 8 * lam ^ 3 - 399 / 16 * lam ^ 4) * t ^ 2 +
      (-525 / 16 * lam + 4191 / 32 * lam ^ 2 - 2583 / 16 * lam ^ 3 + 2037 / 32 * lam ^ 4) * t ^ 4 ∧
    pbH lam t 5 = (135 / 8 * lam - 1053 / 16 * lam ^ 2 + 2709 / 32 * lam ^ 3 - 693 / 16 * lam ^ 4 +
        231 / 32 * lam ^ 5) * t +
      (-315 / 4 * lam + 3009 / 8 * lam ^ 2 - 9807 / 16 * lam ^ 3 + 3339 / 8 * lam ^ 4 -
        1617 / 16 * lam ^ 5) * t ^ 3 +
      (567 / 8 * lam - 6285 / 16 * lam ^ 2 + 24045 / 32 * lam ^ 3 - 9765 / 16 * lam ^ 4 +
        5775 / 32 * lam ^ 5) * t ^ 5 ∧
    pbH lam t 6 =
      (105 / 32 * lam - 963 / 64 * lam ^ 2 + 3087 / 128 * lam ^ 3 - 2205 / 128 * lam ^ 4 +
        693 / 128 * lam ^ 5 - 77 / 128 * lam ^ 6) +
      (-2205 / 32 * lam + 24543 / 64 * lam ^ 2 - 98343 / 128 * lam ^ 3 + 91413 / 128 * lam ^ 4 -
        39501 / 128 * lam ^ 5 + 6237 / 128 * lam ^ 6) * t ^ 2 +
      (6615 / 32 * lam - 85005 / 64 * lam ^ 2 + 398349 / 128 * lam ^ 3 - 441567 / 128 * lam ^ 4 +
        234927 / 128 * lam ^ 5 - 48279 / 128 * lam ^ 6) * t ^ 4 +
      (-4851 / 32 * lam + 69825 / 64 * lam ^ 2 - 367773 / 128 * lam ^ 3 + 460719 / 128 * lam ^ 4 -
        279279 / 128 * lam ^ 5 + 66143 / 128 * lam ^ 6) * t ^ 6 := by
  let w1 := pbW lam t; have hw0 : w1 0 = 0 := rfl
  have ne0 {k : Fin 7} (h : (k : ℕ) ≠ 0) : k ≠ 0 := fun e => h (congr_arg Fin.val e)
  have hw1 : w1 1 = -4 * lam * t := by
    dsimp only [w1, pbW, lgA, chB, isValue, cons_val_one, cons_val_zero]
    rw [if_neg (ne0 (by norm_num))]; ring
  have hw2 : w1 2 = (-3 * lam + lam ^ 2) + (9 * lam + 3 * lam ^ 2) * t ^ 2 := by
    dsimp only [w1, pbW, lgA, chB, isValue, cons_val]; rw [if_neg (ne0 (by norm_num))]; ring
  have hw3 : w1 3 = (12 * lam) * t + (-20 * lam - 12 * lam ^ 2) * t ^ 3 := by
    dsimp only [w1, pbW, lgA, chB, isValue, cons_val]; rw [if_neg (ne0 (by norm_num))]; ring
  have hw4 : w1 4 = (15 / 4 * lam - 3 / 4 * lam ^ 2) + (-75 / 2 * lam - 21 / 2 * lam ^ 2) * t ^ 2 +
      (175 / 4 * lam + 145 / 4 * lam ^ 2) * t ^ 4 := by
    dsimp only [w1, pbW, lgA, chB, isValue, cons_val]; rw [if_neg (ne0 (by norm_num))]; ring
  have hw5 : w1 5 = (-45 / 2 * lam - 3 / 2 * lam ^ 2) * t + (105 * lam + 55 * lam ^ 2) * t ^ 3 +
      (-189 / 2 * lam - 195 / 2 * lam ^ 2) * t ^ 5 := by
    dsimp only [w1, pbW, lgA, chB, isValue, cons_val]; rw [if_neg (ne0 (by norm_num))]; ring
  have hw6 : w1 6 = (-35 / 8 * lam + 3 / 8 * lam ^ 2) +
      (735 / 8 * lam + 225 / 8 * lam ^ 2) * t ^ 2 +
      (-2205 / 8 * lam - 1635 / 8 * lam ^ 2) * t ^ 4 +
      (1617 / 8 * lam + 1967 / 8 * lam ^ 2) * t ^ 6 := by
    dsimp only [w1, pbW, lgA, chB, isValue, cons_val]; rw [if_neg (ne0 (by norm_num))]; ring
  have hmul0 {a : Fin 7 → ℝ} (ha0 : a 0 = 0) :
      s6M a w1 0 = 0 ∧ s6M a w1 1 = 0 ∧ s6M a w1 2 = a 1 * w1 1 ∧
      s6M a w1 3 = a 1 * w1 2 + a 2 * w1 1 ∧
      s6M a w1 4 = a 1 * w1 3 + a 2 * w1 2 + a 3 * w1 1 ∧
      s6M a w1 5 = a 1 * w1 4 + a 2 * w1 3 + a 3 * w1 2 + a 4 * w1 1 ∧
      s6M a w1 6 = a 1 * w1 5 + a 2 * w1 4 + a 3 * w1 3 + a 4 * w1 2 + a 5 * w1 1 := by
    dsimp only [s6M, isValue, cons_val_zero, cons_val_one, cons_val]
    simp_rw [ha0, hw0, mul_zero, zero_mul, add_zero, zero_add, and_self]
  obtain ⟨w2_0, w2_1, w2_2, w2_3, w2_4, w2_5, w2_6⟩ := hmul0 hw0
  obtain ⟨w3_0, w3_1, w3_2, w3_3, w3_4, w3_5, w3_6⟩ := hmul0 w2_0
  obtain ⟨w4_0, w4_1, w4_2, w4_3, w4_4, w4_5, w4_6⟩ := hmul0 w3_0
  obtain ⟨w5_0, w5_1, w5_2, w5_3, w5_4, w5_5, w5_6⟩ := hmul0 w4_0
  obtain ⟨w6_0, w6_1, w6_2, w6_3, w6_4, w6_5, w6_6⟩ := hmul0 w5_0
  have e22 : s6M w1 w1 2 = 16 * lam ^ 2 * t ^ 2 := by rw [w2_2, hw1]; ring
  have e23 : s6M w1 w1 3 =
      (24 * lam ^ 2 - 8 * lam ^ 3) * t + (-72 * lam ^ 2 - 24 * lam ^ 3) * t ^ 3 := by
    rw [w2_3, hw1, hw2]; ring
  have e24 : s6M w1 w1 4 = (9 * lam ^ 2 - 6 * lam ^ 3 + lam ^ 4) +
      (-150 * lam ^ 2 + 6 * lam ^ 4) * t ^ 2 +
      (241 * lam ^ 2 + 150 * lam ^ 3 + 9 * lam ^ 4) * t ^ 4 := by rw [w2_4, hw1, hw2, hw3]; ring
  have e25 : s6M w1 w1 5 = (-102 * lam ^ 2 + 30 * lam ^ 3) * t +
      (636 * lam ^ 2 + 188 * lam ^ 3 - 24 * lam ^ 4) * t ^ 3 +
      (-710 * lam ^ 2 - 626 * lam ^ 3 - 72 * lam ^ 4) * t ^ 5 := by
    rw [w2_5, hw1, hw2, hw3, hw4]; ring
  have e33 : s6M (s6M w1 w1) w1 3 = -64 * lam ^ 3 * t ^ 3 := by
    rw [w3_3, w2_1, zero_mul, zero_add, e22, hw1]; ring
  have e34 : s6M (s6M w1 w1) w1 4 = (-144 * lam ^ 3 + 48 * lam ^ 4) * t ^ 2 +
      (432 * lam ^ 3 + 144 * lam ^ 4) * t ^ 4 := by
    rw [w3_4, w2_1, zero_mul, zero_add, e22, e23, hw1, hw2]; ring
  have e35 : s6M (s6M w1 w1) w1 5 = (-108 * lam ^ 3 + 72 * lam ^ 4 - 12 * lam ^ 5) * t +
      (1224 * lam ^ 3 - 72 * lam ^ 5) * t ^ 3 +
      (-1932 * lam ^ 3 - 1224 * lam ^ 4 - 108 * lam ^ 5) * t ^ 5 := by
    rw [w3_5, w2_1, zero_mul, zero_add, e22, e23, e24, hw1, hw2, hw3]; ring
  have e44 : s6M (s6M (s6M w1 w1) w1) w1 4 = 256 * lam ^ 4 * t ^ 4 := by
    rw [w4_4, w3_1, w3_2, w2_1, zero_mul, zero_add, e33, hw1]; ring
  have e45 : s6M (s6M (s6M w1 w1) w1) w1 5 =
      (768 * lam ^ 4 - 256 * lam ^ 5) * t ^ 3 + (-2304 * lam ^ 4 - 768 * lam ^ 5) * t ^ 5 := by
    rw [w4_5, w3_1, w3_2, w2_1, zero_mul, zero_add, e33, e34, hw1, hw2]; ring
  have e55 : s6M (s6M (s6M (s6M w1 w1) w1) w1) w1 5 = -1024 * lam ^ 5 * t ^ 5 := by
    rw [w5_5, w4_1, w4_2, w4_3, w3_2, w3_1, w2_1, e44, hw1]; ring
  have e26 : s6M w1 w1 6 = (-45 / 2 * lam ^ 2 + 12 * lam ^ 3 - 3 / 2 * lam ^ 4) +
      (1233 / 2 * lam ^ 2 + 9 * lam ^ 3 - 51 / 2 * lam ^ 4) * t ^ 2 +
      (-4515 / 2 * lam ^ 2 - 1272 * lam ^ 3 + 19 / 2 * lam ^ 4) * t ^ 4 +
      (3887 / 2 * lam ^ 2 + 2175 * lam ^ 3 + 723 / 2 * lam ^ 4) * t ^ 6 := by
    rw [w2_6, hw1, hw2, hw3, hw4, hw5]; ring
  have e36 : s6M (s6M w1 w1) w1 6 = (-27 * lam ^ 3 + 27 * lam ^ 4 - 9 * lam ^ 5 + lam ^ 6) +
      (1287 * lam ^ 3 - 405 * lam ^ 4 - 27 * lam ^ 5 + 9 * lam ^ 6) * t ^ 2 +
      (-6561 * lam ^ 3 - 1995 * lam ^ 4 + 369 * lam ^ 5 + 27 * lam ^ 6) * t ^ 4 +
      (7149 * lam ^ 3 + 6501 * lam ^ 4 + 1107 * lam ^ 5 + 27 * lam ^ 6) * t ^ 6 := by
    rw [w3_6, w2_1, zero_mul, zero_add, e22, e23, e24, e25, hw1, hw2, hw3, hw4]; ring
  have e46 : s6M (s6M (s6M w1 w1) w1) w1 6 =
      (864 * lam ^ 4 - 576 * lam ^ 5 + 96 * lam ^ 6) * t ^ 2 +
      (-8256 * lam ^ 4 + 576 * lam ^ 6) * t ^ 4 +
      (12896 * lam ^ 4 + 8256 * lam ^ 5 + 864 * lam ^ 6) * t ^ 6 := by
    rw [w4_6, w3_1, w3_2, w2_1, zero_mul, zero_add, e33, e34, e35, hw1, hw2, hw3]; ring
  have e56 : s6M (s6M (s6M (s6M w1 w1) w1) w1) w1 6 = (-3840 * lam ^ 5 + 1280 * lam ^ 6) * t ^ 4 +
      (11520 * lam ^ 5 + 3840 * lam ^ 6) * t ^ 6 := by
    rw [w5_6, w4_1, w4_2, w4_3, w3_2, w3_1, w2_1, e44, e45, hw1, hw2]; ring
  have e66 : s6M (s6M (s6M (s6M (s6M w1 w1) w1) w1) w1) w1 6 = 4096 * lam ^ 6 * t ^ 6 := by
    rw [w6_6, w5_1, w5_2, w5_3, w5_4, w4_3, w4_2, w4_1, w3_2, w3_1, w2_1, e55, hw1]; ring
  dsimp only [w1] at hw0 hw1 hw2 hw3 hw4 hw5 hw6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [pbH, isValue]; rw [if_pos rfl, hw0, w2_0, w3_0, w4_0, w5_0, w6_0]; ring
  · dsimp only [pbH, isValue]; rw [if_neg (ne0 (by norm_num)),
      hw1, w2_1, w3_1, w4_1, w5_1, w6_1]; ring
  · dsimp only [pbH, isValue]; rw [if_neg (ne0 (by norm_num)),
      w6_2, w5_2, w4_2, w3_2, w5_1, w4_1, w3_1, w2_1, e22, hw2]; ring
  · dsimp only [pbH, isValue]; rw [if_neg (ne0 (by norm_num)),
      w6_3, w5_3, w4_3, w5_2, w4_2, w3_2, w5_1, w4_1, w3_1, w2_1, e33, e23, hw3]; ring
  · dsimp only [pbH, isValue]; rw [if_neg (ne0 (by norm_num)),
      w6_4, w5_4, w5_3, w4_3, w5_2, w4_2, w3_2, w5_1, w4_1, w3_1, w2_1, e44, e34, e24, hw4]; ring
  · dsimp only [pbH, isValue]; rw [if_neg (ne0 (by norm_num)),
      w6_5, w5_4, w5_3, w5_2, w5_1, w4_3, w4_2, w4_1, w3_2, w3_1, w2_1,
      e55, e45, e35, e25, hw5]; ring
  · dsimp only [pbH, isValue]; rw [if_neg (ne0 (by norm_num)), e66, e56, e46, e36, e26, hw6]; ring
private lemma pbSer_c (lam : ℝ) : ∀ k : Fin 7, Continuous (fun t : ℝ => pSr lam t k) := by
  have cp (a : ℝ) (n : ℕ) : Continuous (fun t : ℝ => a * t ^ n) := cCM (continuous_pow n) a
  have cc (a : ℝ) : Continuous (fun _ : ℝ => a) := continuous_const
  have hcA : ∀ k : Fin 7, Continuous (fun t : ℝ => lgA t k)
    | ⟨0, _⟩ => cc _ | ⟨1, _⟩ => cCM continuous_id _
    | ⟨2, _⟩ => cAdd (cc _) (cp _ 2) | ⟨3, _⟩ => cSub (cCM continuous_id _) (cp _ 3)
    | ⟨4, _⟩ => cAdd (cSub (cc _) (cp _ 2)) (cp _ 4)
    | ⟨5, _⟩ => cSub (cAdd (cCM continuous_id _) (cp _ 3)) (cp _ 5)
    | ⟨6, _⟩ => cAdd (cSub (cAdd (cc _) (cp _ 2)) (cp _ 4)) (cp _ 6)
  have hcB : ∀ k : Fin 7, Continuous (fun t : ℝ => chB t k)
    | ⟨0, _⟩ => cc _ | ⟨1, _⟩ => cCM continuous_id _
    | ⟨2, _⟩ => cAdd (cc _) (cp _ 2) | ⟨3, _⟩ => cSub (cCM continuous_id _) (cp _ 3)
    | ⟨4, _⟩ => cAdd (cSub (cc _) (cp _ 2)) (cp _ 4)
    | ⟨5, _⟩ => cSub (cAdd (cCM continuous_id _) (cp _ 3)) (cp _ 5)
    | ⟨6, _⟩ => cAdd (cSub (cAdd (cc _) (cp _ 2)) (cp _ 4)) (cp _ 6)
  have hcU (k : Fin 7) : Continuous (fun t : ℝ => pbUp lam t k) := by
    dsimp only [pbUp]; split_ifs; exacts [cc _, cCM (hcA k) _]
  have hcW (k : Fin 7) : Continuous (fun t : ℝ => pbW lam t k) := by
    dsimp only [pbW]; split_ifs; exacts [cc _, cAdd (cCM (hcA k) _) (cCM (hcB k) _)]
  have hcM {f g : ℝ → Fin 7 → ℝ} (hf : ∀ k, Continuous (fun t => f t k))
      (hg : ∀ k, Continuous (fun t => g t k)) :
      ∀ k : Fin 7, Continuous (fun t => s6M (f t) (g t) k)
    | ⟨0, _⟩ => cMul (hf 0) (hg 0) | ⟨1, _⟩ => cAdd (cMul (hf 0) (hg 1)) (cMul (hf 1) (hg 0))
    | ⟨2, _⟩ => cAdd (cAdd (cMul (hf 0) (hg 2)) (cMul (hf 1) (hg 1))) (cMul (hf 2) (hg 0))
    | ⟨3, _⟩ => cAdd (cAdd (cAdd (cMul (hf 0) (hg 3)) (cMul (hf 1) (hg 2)))
        (cMul (hf 2) (hg 1))) (cMul (hf 3) (hg 0))
    | ⟨4, _⟩ => cAdd (cAdd (cAdd (cAdd (cMul (hf 0) (hg 4)) (cMul (hf 1) (hg 3)))
        (cMul (hf 2) (hg 2))) (cMul (hf 3) (hg 1))) (cMul (hf 4) (hg 0))
    | ⟨5, _⟩ => cAdd (cAdd (cAdd (cAdd (cAdd (cMul (hf 0) (hg 5)) (cMul (hf 1) (hg 4)))
        (cMul (hf 2) (hg 3))) (cMul (hf 3) (hg 2))) (cMul (hf 4) (hg 1))) (cMul (hf 5) (hg 0))
    | ⟨6, _⟩ => cAdd (cAdd (cAdd (cAdd (cAdd (cAdd (cMul (hf 0) (hg 6)) (cMul (hf 1) (hg 5)))
        (cMul (hf 2) (hg 4))) (cMul (hf 3) (hg 3))) (cMul (hf 4) (hg 2)))
        (cMul (hf 5) (hg 1))) (cMul (hf 6) (hg 0))
  have w2 := hcM hcW hcW; have w3 := hcM w2 hcW; have w4 := hcM w3 hcW
  have w5 := hcM w4 hcW; have w6 := hcM w5 hcW
  have hcH (k : Fin 7) : Continuous (fun t : ℝ => pbH lam t k) :=
    cAdd (cSub (cAdd (cSub (cAdd (cSub (cc _) (cCM (hcW k) _)) (cCM (w2 k) _))
      (cCM (w3 k) _)) (cCM (w4 k) _)) (cCM (w5 k) _)) (cCM (w6 k) _)
  exact fun k => cSub (hcM hcU hcH k) (cc _)
private lemma pb_sint (lam eps : ℝ) : (1 / 2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1, sr6 (pSr lam t) eps) =
      paintedBallC3 lam * eps ^ 4 + paintedBallC5 lam * eps ^ 6 := by
  have hpMl (f g : ℝ → Fin 7 → ℝ) (hf : ∀ t (k : Fin 7), f (-t) k = (-1 : ℝ) ^ (k : ℕ) * f t k)
      (hg : ∀ t (k : Fin 7), g (-t) k = (-1 : ℝ) ^ (k : ℕ) * g t k) (t : ℝ) :
      ∀ k : Fin 7, s6M (f (-t)) (g (-t)) k = (-1 : ℝ) ^ (k : ℕ) * s6M (f t) (g t) k
    | ⟨0, _⟩ => by
        change s6M _ _ 0 = (-1 : ℝ) ^ 0 * s6M _ _ 0
        simp only [s6M, isValue, cons_val_zero, hf, hg, val_zero]; ring
    | ⟨1, _⟩ => by simp only [s6M, hf, hg]; norm_num [Fin.val]; ring
    | ⟨2, _⟩ => by simp only [s6M, hf, hg]; norm_num [Fin.val]
    | ⟨3, _⟩ => by simp only [s6M, hf, hg]; norm_num [Fin.val]; ring
    | ⟨4, _⟩ => by simp only [s6M, hf, hg]; norm_num [Fin.val]
    | ⟨5, _⟩ => by simp only [s6M, hf, hg]; norm_num [Fin.val]; ring
    | ⟨6, _⟩ => by simp only [s6M, hf, hg]; norm_num [Fin.val]
  have hes (t : ℝ) (k : Fin 7) : lgA (-t) k = (-1 : ℝ) ^ (k : ℕ) * lgA t k := by
    fin_cases k <;> simp only [lgA, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, isValue,
      cons_val_zero, cons_val_one, cons_val] <;> ring
  have hgF (t : ℝ) (k : Fin 7) : chB (-t) k = (-1 : ℝ) ^ (k : ℕ) * chB t k := by
    fin_cases k <;> simp only [chB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, isValue,
      cons_val_zero, cons_val_one, cons_val] <;> ring
  have hfF : ∀ t (k : Fin 7), pbUp lam (-t) k = (-1 : ℝ) ^ (k : ℕ) * pbUp lam t k := by
    intro t k; by_cases hk : k = 0
    · subst hk; simp only [pbUp, ↓reduceIte, val_zero, pow_zero, one_mul]
    · simp only [pbUp, hk, ↓reduceIte, hes]; ring
  have haA : ∀ t (k : Fin 7), pbW lam (-t) k = (-1 : ℝ) ^ (k : ℕ) * pbW lam t k := by
    intro t k; by_cases hk : k = 0
    · subst hk; simp only [pbW, ↓reduceIte, mul_zero]
    · simp only [pbW, hk, ↓reduceIte, hes, hgF]; ring
  let wP : ℕ → ℝ → Fin 7 → ℝ := fun n t => Nat.rec (pbW lam t) (fun _ r => s6M r (pbW lam t)) n
  have hpw : ∀ n t (k : Fin 7), wP n (-t) k = (-1 : ℝ) ^ (k : ℕ) * wP n t k := fun n => by
    induction n with
    | zero => exact haA
    | succ n ih => exact hpMl (wP n) (pbW lam) ih haA
  have hfV : ∀ t (k : Fin 7), pbH lam (-t) k = (-1 : ℝ) ^ (k : ℕ) * pbH lam t k := fun t k => by
    change ((if k = 0 then (1 : ℝ) else 0) - 3 / 4 * wP 0 (-t) k + 21 / 32 * wP 1 (-t) k -
      77 / 128 * wP 2 (-t) k + 1155 / 2048 * wP 3 (-t) k - 4389 / 8192 * wP 4 (-t) k +
      33649 / 65536 * wP 5 (-t) k) = (-1 : ℝ) ^ (k : ℕ) * ((if k = 0 then (1 : ℝ) else 0) -
      3 / 4 * wP 0 t k + 21 / 32 * wP 1 t k - 77 / 128 * wP 2 t k + 1155 / 2048 * wP 3 t k -
      4389 / 8192 * wP 4 t k + 33649 / 65536 * wP 5 t k)
    rw [hpw 0, hpw 1, hpw 2, hpw 3, hpw 4, hpw 5]; split_ifs with hk
    · subst hk; simp only [val_zero, pow_zero]; ring
    · ring
  have hdi : ∀ t (k : Fin 7), pSr lam (-t) k = (-1 : ℝ) ^ (k : ℕ) * pSr lam t k := by
    intro t k; dsimp only [pSr]; rw [hpMl (pbUp lam) (pbH lam) hfF hfV]
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte, val_zero, pow_zero]; ring
    · simp only [hk, ↓reduceIte]; ring
  have hodI {f : ℝ → ℝ} (hodd : ∀ t, f (-t) = -f t) :
      (1 / 2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1, f t) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← integral_of_le (by linarith)]
    have hcomp := intervalIntegral.integral_comp_neg f (a := (-1 : ℝ)) (b := 1)
    simp only [neg_neg, hodd, intervalIntegral.integral_neg] at hcomp; linarith
  have hbv := pbH_ev lam
  have hevI (c0 c2 c4 c6 : ℝ) : (1 / 2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1,
        (c0 + c2 * t ^ 2 + c4 * t ^ 4 + c6 * t ^ 6)) =
      c0 + c2 / 3 + c4 / 5 + c6 / 7 := by
    have ip (n : ℕ) : IntegrableOn (fun t : ℝ => t ^ n) (Icc (-1 : ℝ) 1) :=
      (continuous_pow n).integrableOn_Icc
    have p2 := icc_pow 2; have p4 := icc_pow 4; have p6 := icc_pow 6
    simp only [even_two, show Even (4 : ℕ) from ⟨2, rfl⟩,
      show Even (6 : ℕ) from ⟨3, rfl⟩, ↓reduceIte] at p2 p4 p6
    norm_num at p2 p4 p6
    have hfinI : volume (Icc (-1 : ℝ) 1) ≠ ⊤ := by rw [volume_Icc]; exact ENNReal.ofReal_ne_top
    have jc0 : IntegrableOn (fun _ : ℝ => c0) (Icc (-1 : ℝ) 1) := integrableOn_const hfinI
    have jc2 : IntegrableOn (fun t : ℝ => c2 * t ^ 2) (Icc (-1 : ℝ) 1) := cmI (ip 2) c2
    have jc4 : IntegrableOn (fun t : ℝ => c4 * t ^ 4) (Icc (-1 : ℝ) 1) := cmI (ip 4) c4
    have jc6 : IntegrableOn (fun t : ℝ => c6 * t ^ 6) (Icc (-1 : ℝ) 1) := cmI (ip 6) c6
    have hc0I : (∫ _ in Icc (-1 : ℝ) 1, c0) = 2 * c0 := by
      rw [setIntegral_const, volume_real_Icc_of_le (by norm_num), smul_eq_mul]; ring
    rw [iaddR (addI (addI jc0 jc2) jc4) jc6, iaddR (addI jc0 jc2) jc4, iaddR jc0 jc2,
      icm, icm, icm, hc0I]
    have qk (c I : ℝ) : (1 / 2 : ℝ) * (c * I) = c * ((1 / 2 : ℝ) * I) := by ring
    rw [mul_add, mul_add, mul_add, qk c2, qk c4, qk c6, p2, p4, p6]; ring
  have hi0 : (1 / 2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1, pSr lam t 0) = 0 := by
    have h0 : (fun t : ℝ => pSr lam t 0) = fun _ => 0 := funext fun t => by
      simp only [pSr, s6M, pbUp, (hbv t).1, isValue, ↓reduceIte, cons_val_zero]; ring
    simp only [h0, izR, mul_zero]
  have hi1 : (1 / 2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1, pSr lam t 1) = 0 :=
    hodI fun t => by simpa only [val_one, pow_one, neg_one_mul] using hdi t 1
  have hi3 : (1 / 2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1, pSr lam t 3) = 0 := hodI fun t => by
      have := hdi t 3; norm_num [Fin.coe_ofNat_eq_mod] at this; linarith
  have hi5 : (1 / 2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1, pSr lam t 5) = 0 := hodI fun t => by
      have := hdi t 5; norm_num [Fin.coe_ofNat_eq_mod] at this; linarith
  have hi2 : (1 / 2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1, pSr lam t 2) = 0 := by
    have heq : (fun t : ℝ => pSr lam t 2) = fun t =>
        (3 / 4 * lam - 3 / 4 * lam ^ 2) + (-9 / 4 * lam + 9 / 4 * lam ^ 2) * t ^ 2 +
        0 * t ^ 4 + 0 * t ^ 6 := funext fun t => by
      obtain ⟨h0, h1, h2, _, _, _, _⟩ := hbv t
      dsimp only [pSr, s6M, pbUp, lgA, isValue, cons_val_zero, cons_val_one, cons_val]
      simp only [reduceEq, ↓reduceIte]; rw [h0, h1, h2]; ring
    rw [heq, hevI]; ring
  have hi4 : (1 / 2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1, pSr lam t 4) = paintedBallC3 lam := by
    have heq : (fun t : ℝ => pSr lam t 4) = fun t =>
        (-15 / 16 * lam + 99 / 32 * lam ^ 2 - 45 / 16 * lam ^ 3 + 21 / 32 * lam ^ 4) +
        (75 / 8 * lam - 549 / 16 * lam ^ 2 + 315 / 8 * lam ^ 3 - 231 / 16 * lam ^ 4) * t ^ 2 +
        (-175 / 16 * lam + 1299 / 32 * lam ^ 2 - 765 / 16 * lam ^ 3 + 581 / 32 * lam ^ 4) * t ^ 4 +
        0 * t ^ 6 := funext fun t => by
      obtain ⟨h0, h1, h2, h3, h4, _, _⟩ := hbv t
      dsimp only [pSr, s6M, pbUp, lgA, isValue, cons_val_zero, cons_val_one, cons_val]
      simp only [reduceEq, ↓reduceIte]; rw [h0, h1, h2, h3, h4]; ring
    rw [heq, hevI, paintedBallC3]; ring
  have hi6 : (1 / 2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1, pSr lam t 6) = paintedBallC5 lam := by
    have heq : (fun t : ℝ => pSr lam t 6) = fun t =>
        (35 / 32 * lam - 423 / 64 * lam ^ 2 + 1665 / 128 * lam ^ 3 - 1449 / 128 * lam ^ 4 +
          567 / 128 * lam ^ 5 - 77 / 128 * lam ^ 6) +
        (-735 / 32 * lam + 9747 / 64 * lam ^ 2 - 44505 / 128 * lam ^ 3 + 46809 / 128 * lam ^ 4 -
          23247 / 128 * lam ^ 5 + 4389 / 128 * lam ^ 6) * t ^ 2 +
        (2205 / 32 * lam - 30825 / 64 * lam ^ 2 + 153315 / 128 * lam ^ 3 - 179571 / 128 * lam ^ 4 +
          101493 / 128 * lam ^ 5 - 22407 / 128 * lam ^ 6) * t ^ 4 +
        (-1617 / 32 * lam + 23181 / 64 * lam ^ 2 - 119715 / 128 * lam ^ 3 + 146251 / 128 * lam ^ 4 -
          86373 / 128 * lam ^ 5 + 19943 / 128 * lam ^ 6) * t ^ 6 := funext fun t => by
      obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hbv t
      have u13 : pbUp lam t 1 * pbH lam t 5 + pbUp lam t 2 * pbH lam t 4 +
          pbUp lam t 3 * pbH lam t 3 =
          (135 / 32 * lam ^ 2 - 621 / 64 * lam ^ 3 + 189 / 32 * lam ^ 4 - 63 / 64 * lam ^ 5) +
          (-4563 / 32 * lam ^ 2 + 25029 / 64 * lam ^ 3 - 11151 / 32 * lam ^ 4 +
            8127 / 64 * lam ^ 5 - 231 / 16 * lam ^ 6) * t ^ 2 +
          (16425 / 32 * lam ^ 2 - 111567 / 64 * lam ^ 3 + 65499 / 32 * lam ^ 4 -
            66717 / 64 * lam ^ 5 + 1617 / 8 * lam ^ 6) * t ^ 4 +
          (-14061 / 32 * lam ^ 2 + 112479 / 64 * lam ^ 3 - 78617 / 32 * lam ^ 4 +
            96453 / 64 * lam ^ 5 - 5775 / 16 * lam ^ 6) * t ^ 6 := by
        dsimp only [pbUp, lgA, isValue, cons_val_one, cons_val]
        simp only [reduceEq, ↓reduceIte]; rw [h3, h4, h5]; ring
      have u46 : pbUp lam t 4 * pbH lam t 2 + pbUp lam t 5 * pbH lam t 1 +
          pbUp lam t 6 * pbH lam t 0 =
          (-35 / 16 * lam + 135 / 32 * lam ^ 2 - 45 / 32 * lam ^ 3) +
          (735 / 16 * lam - 2835 / 32 * lam ^ 2 + 945 / 32 * lam ^ 3) * t ^ 2 +
          (-2205 / 16 * lam + 10665 / 32 * lam ^ 2 - 5475 / 32 * lam ^ 3) * t ^ 4 +
          (1617 / 16 * lam - 9261 / 32 * lam ^ 2 + 5775 / 32 * lam ^ 3) * t ^ 6 := by
        dsimp only [pbUp, lgA, isValue, cons_val]
        simp only [reduceEq, ↓reduceIte]; rw [h0, h1, h2]; ring
      have hs6 : pSr lam t 6 = pbH lam t 6 + (pbUp lam t 1 * pbH lam t 5 +
          pbUp lam t 2 * pbH lam t 4 + pbUp lam t 3 * pbH lam t 3) +
          (pbUp lam t 4 * pbH lam t 2 + pbUp lam t 5 * pbH lam t 1 +
          pbUp lam t 6 * pbH lam t 0) := by
        have hp0 : pbUp lam t 0 = 1 := rfl
        dsimp only [pSr, s6M, isValue, cons_val]; simp only [reduceEq, ↓reduceIte]; rw [hp0]; ring
      rw [hs6, h6, u13, u46]; ring
    rw [heq, hevI, paintedBallC5]; ring
  have hcS := pbSer_c lam
  have ik (k : Fin 7) (c : ℝ) : IntegrableOn (fun t : ℝ => pSr lam t k * c) (Icc (-1 : ℝ) 1) :=
    ((hcS k).mul continuous_const).integrableOn_Icc
  dsimp only [sr6]
  have i0 : IntegrableOn (fun t : ℝ => pSr lam t 0) (Icc (-1 : ℝ) 1) := (hcS 0).integrableOn_Icc
  have s1 := addI i0 (ik 1 eps); have s2 := addI s1 (ik 2 (eps ^ 2))
  have s3 := addI s2 (ik 3 (eps ^ 3)); have s4 := addI s3 (ik 4 (eps ^ 4))
  have s5 := addI s4 (ik 5 (eps ^ 5))
  rw [iaddR s5 (ik 6 (eps ^ 6)), iaddR s4 (ik 5 (eps ^ 5)), iaddR s3 (ik 4 (eps ^ 4)),
    iaddR s2 (ik 3 (eps ^ 3)), iaddR s1 (ik 2 (eps ^ 2)), iaddR i0 (ik 1 eps),
    imc, imc, imc, imc,
    imc, imc]
  have mul_half (k : Fin 7) (p : ℝ) : (1 / 2 : ℝ) * ((∫ t in Icc (-1 : ℝ) 1, pSr lam t k) * p) =
      ((1 / 2 : ℝ) * ∫ t in Icc (-1 : ℝ) 1, pSr lam t k) * p := by ring
  simp only [mul_add, mul_half, hi0, hi1, hi2, hi3, hi4, hi5, hi6]; ring
private lemma pb_core [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu]
    {a0 c0 : Vec3} {R0 R1 r rhop : ℝ} {rhoK : Vec3 → ℝ}
    (ha : a0 ≠ c0) (hR0 : 0 < R0) (hR1 : 0 ≤ R1) (hsub : R1 + ‖a0 - c0‖ ≤ R0)
    (hr : 0 < r) (hrhop : 0 < rhop)
    (hintK : Integrable rhoK) (hnnK : ∀ x, 0 ≤ rhoK x)
    (hsuppK : ∀ x, R1 < ‖x - c0‖ → rhoK x = 0)
    (hradK : ∀ g : SO3, ∀ x : Vec3, rhoK (c0 + rotVec g (x - c0)) = rhoK x)
    (hmK : 0 < totalMass rhoK) :
    let K := closedBall a0 R0; let rhoG := paintDensity K r rhoK rhop; let a := ‖a0 - c0‖
    let mp := rhop * (4 / 3 * pi * ((R0 + r) ^ 3 - R0 ^ 3)); let lam := mp / (totalMass rhoK + mp)
    paintBody K r = closedBall a0 (R0 + r) ∧
    Integrable rhoG ∧ (∀ x, 0 ≤ rhoG x) ∧
    (∀ x, R0 + r + a < ‖x - c0‖ → rhoG x = 0) ∧
    totalMass rhoG = totalMass rhoK + mp ∧
    0 < mp ∧ 0 < lam ∧ lam < 1 ∧
    centerOfMass rhoK = c0 ∧
    centerOfMass rhoG = c0 + lam • (a0 - c0) ∧
    (∀ r0 : Vec3, R0 + r + a < ‖c0 - r0‖ → ∀ g : SO3, rotatedForce rhoG 1 1 r0 c0 g =
        totalMass rhoK • newtonField 1 1 r0 c0 +
          mp • newtonField 1 1 r0 (c0 + rotVec g (a0 - c0))) ∧
    (∀ r0 : Vec3, R0 + r + a < ‖c0 - r0‖ → 16 * a ≤ ‖c0 - r0‖ →
      |radialShift rhoG c0 r0 mu - (paintedBallC3 lam * a ^ 4 / ‖c0 - r0‖ ^ 3 +
            paintedBallC5 lam * a ^ 6 / ‖c0 - r0‖ ^ 5)| ≤
        200000000000 * a ^ 7 / ‖c0 - r0‖ ^ 6) ∧
    quadrupoleDipoleCoeff rhoG c0 = paintedBallC3 lam * a ^ 4 := by
  intro K rhoG a mp lam; have had : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
  have hbE : IsCompact K := kCB a0 R0
  have hau : ∀ x, x ∉ K → rhoK x = 0 := fun x hx => hsuppK x (by
    by_contra hle
    refine hx (mem_closedBall.mpr ?_)
    rw [dist_eq_norm, show x - a0 = (x - c0) - (a0 - c0) by abel]
    exact (norm_sub_le _ _).trans (by linarith))
  have haz : paintBody K r = closedBall a0 (R0 + r) := by
    rw [pBm isClosed_closedBall hr.le]
    ext x; simp only [minkowskiSum, mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [show y + z - a0 = (y - a0) + z by abel]; exact (norm_add_le _ _).trans (add_le_add hy hz)
    · intro hx; by_cases hxa : ‖x - a0‖ ≤ R0
      · exact ⟨x, hxa, 0, by simp only [norm_zero, hr.le], (add_zero x).symm⟩
      · have hpos : 0 < ‖x - a0‖ := by linarith
        let s : ℝ := R0 / ‖x - a0‖; have hs0 : 0 ≤ s := div_nonneg hR0.le hpos.le
        have hs1 : s ≤ 1 := (div_le_one hpos).mpr (le_of_not_ge hxa)
        refine ⟨a0 + s • (x - a0), ?_, (1 - s) • (x - a0), ?_, by
          ext i; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring⟩
        · rw [add_sub_cancel_left, norm_smul, norm_eq_abs, abs_of_nonneg hs0]
          dsimp only [s]; rw [div_mul_cancel₀ _ (hpos.ne')]
        · rw [norm_smul, norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs1)]; dsimp only [s]
          calc (1 - R0 / ‖x - a0‖) * ‖x - a0‖ = ‖x - a0‖ - R0 := by
                rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
            _ ≤ r := by linarith
  have haR : ∀ R : ℝ, 0 ≤ R → volume.real (closedBall a0 R) = 4 / 3 * pi * R ^ 3 :=
    fun R hR => by
      rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three,
        toReal_mul, toReal_pow, toReal_ofReal hR,
        toReal_ofReal (by positivity)]; ring
  have hbA : K ⊆ closedBall a0 (R0 + r) :=
    closedBall_subset_closedBall (le_add_of_nonneg_right hr.le)
  have hbX : volume.real (paintBody K r \ K) = 4 / 3 * pi * ((R0 + r) ^ 3 - R0 ^ 3) := by
    rw [haz, measureReal_sdiff hbA mCB
      (kCB _ _).measure_lt_top.ne, haR (R0 + r) (add_nonneg hR0.le hr.le),
      haR R0 hR0.le]; ring
  have haj : 0 < mp := by
    dsimp only [mp]
    have : R0 ^ 3 < (R0 + r) ^ 3 :=
      pow_lt_pow_left₀ (lt_add_of_pos_right R0 hr) hR0.le (Nat.succ_ne_zero 2)
    exact mul_pos hrhop (mul_pos (mul_pos (by norm_num) pi_pos) (by linarith))
  have hpar := parallel_body_and_centroid_shift K rhoK r rhop hbE
    ⟨a0, mem_closedBall_self hR0.le⟩ hr hintK hnnK hau hmK hrhop
  have hintG : Integrable rhoG := int_pai hbE hr.le hintK hau rhop
  have hnnG : ∀ x, 0 ≤ rhoG x := fun x => add_nonneg (indicator_nonneg (fun y _ => hnnK y) x)
    (indicator_nonneg (fun _ _ => hrhop.le) x)
  have hsuppG : ∀ x, R0 + r + a < ‖x - c0‖ → rhoG x = 0 := fun x hx => by
    have hxG : x ∉ paintBody K r := by
      rw [haz, mem_closedBall, dist_eq_norm]; intro hle
      have : ‖x - c0‖ ≤ R0 + r + a := by
        rw [show x - c0 = (x - a0) + (a0 - c0) by abel]
        exact (norm_add_le _ _).trans (add_le_add hle le_rfl)
      linarith
    have hxK : x ∉ K := fun h => hxG (haz ▸ hbA h)
    simp only [rhoG, paintDensity, indicator_of_notMem hxK,
      indicator_of_notMem (fun h : x ∈ paintBody K r \ K => hxG h.1), add_zero]
  have hmG : totalMass rhoG = totalMass rhoK + mp := by rw [tot_pai hbE hr.le hintK hau rhop, hbX]
  have hMp : 0 < totalMass rhoK + mp := add_pos hmK haj
  have haa : 0 < totalMass rhoG := hmG.symm ▸ hMp
  have hlam0 : 0 < lam := div_pos haj hMp
  have hlam1 : lam < 1 := (div_lt_one hMp).mpr (lt_add_of_pos_left mp hmK)
  have hcmK : centerOfMass rhoK = c0 := by
    have hfE : Integrable (fun x : Vec3 => rhoK x • (x - c0)) := by
      refine Integrable.mono' (cmI hintK.norm R1)
        (hintK.aestronglyMeasurable.smul (continuous_id.sub continuous_const).aestronglyMeasurable)
        (of_forall fun x => ?_)
      by_cases hx : ‖x - c0‖ ≤ R1
      · rw [norm_smul, mul_comm]; exact mlr hx (norm_nonneg _)
      · rw [hsuppK x (lt_of_not_ge hx), zero_smul, norm_zero, norm_zero, mul_zero]
    have haV : Integrable (fun x : Vec3 => rhoK x • x) :=
      (hfE.add (smcV hintK c0)).congr (of_forall fun x => by
        simp only [Pi.add_apply, smul_sub, sub_add_cancel])
    have hbn : MeasurePreserving (fun x : Vec3 => (2 : ℝ) • c0 - x) volume volume := by
      have : (fun x : Vec3 => (2 : ℝ) • c0 - x) = fun x => -x + (2 : ℝ) • c0 := funext fun x => by
        abel
      rw [this]; exact (measurePreserving_add_right volume
        ((2 : ℝ) • c0)).comp (Measure.measurePreserving_neg volume)
    have hdw : ∀ x : Vec3, rhoK ((2 : ℝ) • c0 - x) = rhoK x := fun x => by
      by_cases hx0 : x = c0
      · subst hx0; congr 1; ext i; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
      · have hn : 0 < ‖x - c0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx0)
        let u := ‖x - c0‖⁻¹ • (x - c0)
        have hu : ‖u‖ = 1 := by
          simp only [u, norm_smul, norm_eq_abs, abs_inv, abs_of_pos hn, ic0 (hn.ne')]
        obtain ⟨g, hg⟩ := so3_sph u (-u) hu (by rw [norm_neg, hu])
        have hgx : rotVec g (x - c0) = -(x - c0) := by
          have : x - c0 = ‖x - c0‖ • u := by simp only [u, smul_smul, mc0 (hn.ne'), one_smul]
          conv_lhs => rw [this, rot_smul, hg, smul_neg, ← this]
        have heq : (2 : ℝ) • c0 - x = c0 + rotVec g (x - c0) := by
          rw [hgx]; ext i
          simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring
        rw [heq, hradK]
    have hz0 : (∫ x : Vec3, rhoK x • (x - c0)) = 0 := by
      have hme : MeasurableEmbedding (fun x : Vec3 => (2 : ℝ) • c0 - x) := by
        rw [show (fun x : Vec3 => (2 : ℝ) • c0 - x) = fun x => -x + (2 : ℝ) • c0 from
          funext fun _ => by abel]
        exact ((Homeomorph.neg Vec3).trans (Homeomorph.addRight ((2 : ℝ) • c0))).measurableEmbedding
      have h1 := hbn.integral_comp hme (fun x : Vec3 => rhoK x • (x - c0))
      have h2 : (∫ x : Vec3, rhoK ((2 : ℝ) • c0 - x) • (((2 : ℝ) • c0 - x) - c0)) =
          -∫ x : Vec3, rhoK x • (x - c0) := by
        rw [← integral_neg]; refine congr_arg _ (funext fun x => ?_)
        rw [hdw x, show (2 : ℝ) • c0 - x - c0 = -(x - c0) by
          ext i; simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring, smul_neg]
      rw [h2] at h1
      ext i; have h1i := congr_arg (fun v : Vec3 => v i) h1
      rw [neg_apply] at h1i; rw [zero_apply]; linarith
    have hgQ : (∫ x : Vec3, rhoK x • x) = totalMass rhoK • c0 := by
      have := isubV haV (smcV hintK c0); simp only [← smul_sub] at this
      rw [hz0, iscV, ← totalMass, eq_comm, sub_eq_zero] at this; exact this
    simp only [centerOfMass, hgQ, smul_smul, ic0 (hmK.ne'), one_smul]
  have hdS : setCentroid (paintBody K r \ K) = a0 := by
    have heu : paintBody K r \ K = closedBall a0 (R0 + r) \ closedBall a0 R0 := by rw [haz]
    have hby : MeasurableSet (paintBody K r \ K) := heu ▸ mCB.diff mCB
    have heO : volume (paintBody K r \ K) < ⊤ :=
      lt_of_le_of_lt (MeasureTheory.measure_mono sdiff_subset)
        (haz ▸ (kCB a0 (R0 + r)).measure_lt_top)
    have hay : IntegrableOn (fun x : Vec3 => x - a0) (paintBody K r \ K) :=
      ((continuous_id.sub continuous_const).continuousOn.integrableOn_compact
        (kCB a0 (R0 + r))).mono_set (haz ▸ sdiff_subset)
    have hbn : MeasurePreserving (fun x : Vec3 => (2 : ℝ) • a0 - x) volume volume := by
      rw [show (fun x : Vec3 => (2 : ℝ) • a0 - x) = fun x => -x + (2 : ℝ) • a0 from
        funext fun _ => by abel]
      exact (measurePreserving_add_right volume
        ((2 : ℝ) • a0)).comp (Measure.measurePreserving_neg volume)
    have hdb : ∀ x, ((2 : ℝ) • a0 - x) ∈ paintBody K r \ K ↔ x ∈ paintBody K r \ K := by
      intro x; rw [heu]
      have hn : ‖(2 : ℝ) • a0 - x - a0‖ = ‖x - a0‖ := by
        rw [show (2 : ℝ) • a0 - x - a0 = -(x - a0) by
          ext i; simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring, norm_neg]
      simp only [mem_sdiff, mem_closedBall, dist_eq_norm, hn]
    have hz0 : (∫ x in paintBody K r \ K, (x - a0)) = 0 := by
      rw [← iiV hby]
      have hme : MeasurableEmbedding (fun x : Vec3 => (2 : ℝ) • a0 - x) := by
        rw [show (fun x : Vec3 => (2 : ℝ) • a0 - x) = fun x => -x + (2 : ℝ) • a0 from
          funext fun _ => by abel]
        exact ((Homeomorph.neg Vec3).trans (Homeomorph.addRight ((2 : ℝ) • a0))).measurableEmbedding
      have h1 := hbn.integral_comp hme (indicator (paintBody K r \ K) (fun x : Vec3 => x - a0))
      have h2 : (∫ x : Vec3, indicator (paintBody K r \ K) (fun y : Vec3 => y - a0)
          ((2 : ℝ) • a0 - x)) =
          -∫ x : Vec3, indicator (paintBody K r \ K) (fun y : Vec3 => y - a0) x := by
        rw [← integral_neg]; refine congr_arg _ (funext fun x => ?_)
        by_cases hx : x ∈ paintBody K r \ K
        · simp only [indicator_of_mem ((hdb x).mpr hx), indicator_of_mem hx,
            show (2 : ℝ) • a0 - x - a0 = -(x - a0) by
              ext i; simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring]
        · simp only [indicator_of_notMem (mt (hdb x).mp hx), indicator_of_notMem hx, neg_zero]
      rw [h2] at h1
      ext i; have h1i := congr_arg (fun v : Vec3 => v i) h1
      rw [neg_apply] at h1i; rw [zero_apply]; linarith
    have hek : IntegrableOn (fun _ : Vec3 => a0) (paintBody K r \ K) :=
      integrableOn_const (hs := heO.ne)
    have hbc : IntegrableOn (fun x : Vec3 => x) (paintBody K r \ K) :=
      (hay.add hek).congr_fun (fun x _ => by simp only [Pi.add_apply, sub_add_cancel])
        hby
    have hga : (∫ x in paintBody K r \ K, x) = volume.real (paintBody K r \ K) • a0 := by
      have := isubV hbc hek
      rw [hz0, setIntegral_const, eq_comm, sub_eq_zero] at this; exact this
    have hbb : 0 < volume.real (paintBody K r \ K) :=
      she_vol hbE ⟨a0, mem_closedBall_self hR0.le⟩ hr
    simp only [setCentroid, hga, smul_smul, ic0 (hbb.ne'), one_smul]
  have hcmG : centerOfMass rhoG = c0 + lam • (a0 - c0) := by
    have hshift := hpar.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hcmK, hdS, hmG, hbX] at hshift
    dsimp only [rhoG, lam, mp] at hshift ⊢
    rw [← sub_eq_iff_eq_add', hshift, show rhop * (4 / 3 * pi * ((R0 + r) ^ 3 - R0 ^ 3)) =
      (4 / 3 * pi * ((R0 + r) ^ 3 - R0 ^ 3)) * rhop by ring]
  have hforce : ∀ r0 : Vec3, R0 + r + a < ‖c0 - r0‖ → ∀ g : SO3, rotatedForce rhoG 1 1 r0 c0 g =
        totalMass rhoK • newtonField 1 1 r0 c0 +
          mp • newtonField 1 1 r0 (c0 + rotVec g (a0 - c0)) := by
    intro r0 hdist g; have hadd := pDens_add (K := K) (r := r) hau rhop
    have hbr : ∀ x : Vec3, rotatedDensity rhoG c0 g x =
        rhoK x + indicator (closedBall (c0 + rotVec g (a0 - c0)) (R0 + r) \
          closedBall (c0 + rotVec g (a0 - c0)) R0) (fun _ => rhop) x := by
      intro x; simp only [rotatedDensity, rhoG]; rw [congr_fun hadd (rotVec g⁻¹ (x - c0) + c0)]
      have hgG : rhoK (rotVec g⁻¹ (x - c0) + c0) = rhoK x := by rw [add_comm]; exact hradK g⁻¹ x
      have hmem : ∀ R : ℝ, rotVec g⁻¹ (x - c0) + c0 ∈ closedBall a0 R ↔
          x ∈ closedBall (c0 + rotVec g (a0 - c0)) R := fun R => by
        simp only [mem_closedBall, dist_eq_norm]
        have : ‖rotVec g⁻¹ (x - c0) + c0 - a0‖ = ‖x - (c0 + rotVec g (a0 - c0))‖ := by
          rw [← rNm g (rotVec g⁻¹ (x - c0) + c0 - a0)]; congr 1
          rw [show rotVec g⁻¹ (x - c0) + c0 - a0 = rotVec g⁻¹ (x - c0) - (a0 - c0) by abel,
            rot_sub, rot_invR]; abel
        rw [this]
      rw [hgG]; congr 1
      by_cases hx : x ∈ closedBall (c0 + rotVec g (a0 - c0)) (R0 + r) \
          closedBall (c0 + rotVec g (a0 - c0)) R0
      · have hx' : rotVec g⁻¹ (x - c0) + c0 ∈ paintBody K r \ K := by
          rw [haz]; exact ⟨(hmem (R0 + r)).mpr hx.1, mt (hmem R0).mp hx.2⟩
        simp only [indicator_of_mem hx, indicator_of_mem hx']
      · have hx' : rotVec g⁻¹ (x - c0) + c0 ∉ paintBody K r \ K := by
          rw [haz]; exact fun h => hx ⟨(hmem (R0 + r)).mp h.1, mt (hmem R0).mpr h.2⟩
        simp only [indicator_of_notMem hx, indicator_of_notMem hx']
    let ag := c0 + rotVec g (a0 - c0); let shg := closedBall ag (R0 + r) \ closedBall ag R0
    have hdG : R0 + r < ‖ag - r0‖ := by
      have : ‖c0 - r0‖ - a ≤ ‖ag - r0‖ := by
        have h1 : ‖c0 - r0‖ ≤ ‖ag - r0‖ + ‖rotVec g (a0 - c0)‖ := by
          rw [show c0 - r0 = (ag - r0) - rotVec g (a0 - c0) by dsimp only [ag]; abel]
          exact norm_sub_le _ _
        rw [rNm] at h1; dsimp only [a]; linarith
      linarith
    have hbx : R1 < ‖c0 - r0‖ := by linarith
    have hint1 : Integrable (fun x : Vec3 => rhoK x • newtonField 1 1 r0 x) := by
      have h0 := iBF hintK hsuppK 1 1 hR1 hbx 1
      simpa only [rot_one, add_sub_cancel] using h0
    have haW : MeasurableSet shg := mCB.diff mCB
    have hbN : IntegrableOn (newtonField 1 1 r0) shg := by
      have hbP : ContinuousOn (newtonField 1 1 r0) (closedBall ag (R0 + r)) := by
        intro x hx; rw [mem_closedBall, dist_eq_norm] at hx
        have hxr : x ≠ r0 := fun h0 => by subst h0; rw [norm_sub_rev] at hx; linarith
        exact ((((continuousAt_const.div ((continuousAt_id.sub continuousAt_const).norm.pow 3)
          (pnz 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxr)))).neg).smul
          (continuousAt_id.sub continuousAt_const))).continuousWithinAt
      exact (hbP.integrableOn_compact (kCB _ _)).mono_set sdiff_subset
    have hint2 : Integrable
        (fun x : Vec3 => indicator shg (fun _ => rhop) x • newtonField 1 1 r0 x) := by
      have heq : (fun x : Vec3 => indicator shg (fun _ => rhop) x • newtonField 1 1 r0 x) =
          indicator shg (fun x => rhop • newtonField 1 1 r0 x) := funext fun x => by
        by_cases hx : x ∈ shg <;> simp only [indicator_of_mem, indicator_of_notMem, hx,
          not_false_eq_true, zero_smul]
      have hgq : IntegrableOn (fun x => rhop • newtonField 1 1 r0 x) shg :=
        Integrable.smul rhop hbN
      rw [heq]; exact hgq.integrable_indicator haW
    simp only [rotatedForce]
    have hfn : (fun x : Vec3 => rotatedDensity rhoG c0 g x • newtonField 1 1 r0 x) =
        fun x => rhoK x • newtonField 1 1 r0 x +
          indicator shg (fun _ => rhop) x • newtonField 1 1 r0 x := funext fun x => by
      rw [hbr x, add_smul]
    rw [hfn, iaddV hint1 hint2, sRd rhoK 1 1 r0 c0 R1 hintK hsuppK hradK hbx]
    congr 1
    have hbg : (fun x : Vec3 => indicator shg (fun _ => rhop) x • newtonField 1 1 r0 x) =
        indicator shg (fun x => rhop • newtonField 1 1 r0 x) := funext fun x => by
      by_cases hx : x ∈ shg <;> simp only [indicator_of_mem, indicator_of_notMem, hx,
        not_false_eq_true, zero_smul]
    rw [hbg, iiV haW, isV,
      nSh 1 1 r0 ag R0 (R0 + r) hR0.le (le_add_of_nonneg_right hr.le) hdG, smul_smul]
  have hsixth : ∀ r0 : Vec3, R0 + r + a < ‖c0 - r0‖ → 16 * a ≤ ‖c0 - r0‖ →
      |radialShift rhoG c0 r0 mu - (paintedBallC3 lam * a ^ 4 / ‖c0 - r0‖ ^ 3 +
            paintedBallC5 lam * a ^ 6 / ‖c0 - r0‖ ^ 5)| ≤
        200000000000 * a ^ 7 / ‖c0 - r0‖ ^ 6 := by
    intro r0 hdist h16; let D : ℝ := ‖c0 - r0‖
    have hD_pos : 0 < D := by dsimp only [D]; linarith
    let e : Vec3 := outwardUnit c0 r0
    have he : ‖e‖ = 1 := by
      rw [show e = D⁻¹ • (c0 - r0) from rfl, norm_smul, norm_eq_abs, abs_inv,
        abs_of_pos hD_pos]; exact ic0 (hD_pos.ne')
    let u0 : Vec3 := a⁻¹ • (a0 - c0)
    have hu0 : ‖u0‖ = 1 := by
      rw [show u0 = a⁻¹ • (a0 - c0) from rfl, norm_smul, norm_eq_abs, abs_inv,
        abs_of_pos had]; exact ic0 (had.ne')
    let eps : ℝ := a / D; have he0 : 0 ≤ eps := div_nonneg had.le hD_pos.le
    have he1 : eps ≤ 1 / 16 := by
      dsimp only [eps]; rw [div_le_iff₀ hD_pos]; dsimp only [D]; linarith
    let phi : ℝ → ℝ := fun s =>
      let t := max (-1 : ℝ) (min 1 s)
      let w := 2 * eps * t + eps ^ 2; let q := 1 / ((1 + w) * sqrt (1 + w))
      let upar := 1 - lam + lam * ((1 + eps * t) * q)
      let W := 2 * lam * (1 - lam) * ((1 + eps * t) * q - 1) + lam ^ 2 * (1 / (1 + w) ^ 2 - 1)
      upar / (sqrt (1 + W) * sqrt (sqrt (1 + W))) - 1
    have hclA : ∀ s : ℝ, |max (-1 : ℝ) (min 1 s)| ≤ 1 := fun s =>
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hai : ∀ s : ℝ, |s| ≤ 1 → max (-1 : ℝ) (min 1 s) = s := fun s hs => by
      rw [min_eq_right (abs_le.mp hs).2, max_eq_right (abs_le.mp hs).1]
    have hdl : Continuous phi := by
      let tc : ℝ → ℝ := fun s => max (-1 : ℝ) (min 1 s)
      let wc : ℝ → ℝ := fun s => 2 * eps * tc s + eps ^ 2
      let qc : ℝ → ℝ := fun s => 1 / ((1 + wc s) * sqrt (1 + wc s))
      let Wc : ℝ → ℝ := fun s => 2 * lam * (1 - lam) * ((1 + eps * tc s) * qc s - 1) +
        lam ^ 2 * (1 / (1 + wc s) ^ 2 - 1)
      have hct : Continuous tc := continuous_const.max (continuous_const.min continuous_id)
      have hc1 : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
      have hcw : Continuous wc := (continuous_const.mul hct).add continuous_const
      have hwp : ∀ s, 0 < 1 + wc s := fun s => (pb_ap6 hlam0.le hlam1.le he0 he1 (hclA s)).1
      have hcq : Continuous qc := hc1.div
        (cMul (cAdd hc1 hcw) (Real.continuous_sqrt.comp (cAdd hc1 hcw)))
        fun s => (mul_pos (hwp s) (sqrt_pos.mpr (hwp s))).ne'
      have hctq := cMul (cAdd hc1 (cCM hct eps)) hcq
      have hc1W : Continuous (fun s => 1 + Wc s) := cAdd hc1
        (cAdd (cCM (cSub hctq hc1) _) (cCM (cSub (hc1.div ((cAdd hc1 hcw).pow 2)
          fun s => pnz 2 (hwp s).ne') hc1) _))
      have hWp : ∀ s, 0 < 1 + Wc s := fun s => (pb_ap6 hlam0.le hlam1.le he0 he1 (hclA s)).2.1
      have hcs : Continuous (fun s => sqrt (1 + Wc s)) := Real.continuous_sqrt.comp hc1W
      exact ((cAdd continuous_const (cCM hctq lam)).div (cMul hcs (Real.continuous_sqrt.comp hcs))
        fun s => (mul_pos (sqrt_pos.mpr (hWp s))
          (sqrt_pos.mpr (sqrt_pos.mpr (hWp s)))).ne').sub continuous_const
    have heB : ∀ g : SO3, inner ℝ (nFc rhoG r0 c0 g) e /
          (‖nFc rhoG r0 c0 g‖ * sqrt ‖nFc rhoG r0 c0 g‖) - 1 =
        phi (inner ℝ (rotVec g u0) e) := by
      intro g; let t := inner ℝ (rotVec g u0) e
      have ht : |t| ≤ 1 := by simpa only [t, rNm, hu0, he, one_mul] using ain (rotVec g u0) e
      let w := 2 * eps * t + eps ^ 2; let q := 1 / ((1 + w) * sqrt (1 + w))
      obtain ⟨haD, hei, _⟩ := pb_ap6 hlam0.le hlam1.le he0 he1 ht
      have hce : c0 - r0 = D • e := by
        simp only [e, outwardUnit, D, smul_smul, mc0 (hD_pos.ne'), one_smul]
      have hvec : c0 + rotVec g (a0 - c0) - r0 = D • (e + eps • rotVec g u0) := by
        rw [show c0 + rotVec g (a0 - c0) - r0 = (c0 - r0) + rotVec g (a0 - c0) by abel, hce,
          show a0 - c0 = a • u0 by
            simp only [u0, smul_smul, mc0 (had.ne'), one_smul],
          rot_smul, smul_add, smul_smul]
        simp only [eps]; rw [mul_div_cancel₀ _ (hD_pos.ne')]
      have hnsq : ‖e + eps • rotVec g u0‖ ^ 2 = 1 + w := by
        rw [norm_add_sq_real, norm_smul, norm_eq_abs, abs_of_nonneg he0, rNm, hu0,
          he, isr, icV (rotVec g u0) e]; dsimp only [w, t]; ring
      have hnorm : ‖e + eps • rotVec g u0‖ = sqrt (1 + w) := by rw [← hnsq, sqrt_sq (norm_nonneg _)]
      have hpow3 : ‖c0 + rotVec g (a0 - c0) - r0‖ ^ 3 = D ^ 3 * ((1 + w) * sqrt (1 + w)) := by
        rw [hvec, norm_smul, norm_eq_abs, abs_of_pos hD_pos, hnorm, mul_pow,
          show sqrt (1 + w) ^ 3 = sqrt (1 + w) ^ 2 * sqrt (1 + w) by ring, sq_sqrt haD.le]
      have hnf : nFc rhoG r0 c0 g = (1 - lam) • e + (lam * q) • (e + eps • rotVec g u0) := by
        have h1mp : 1 - lam = totalMass rhoK / (totalMass rhoK + mp) := by
          dsimp only [lam]; rw [eq_div_iff hMp.ne', sub_mul, one_mul, div_mul_cancel₀ _ hMp.ne']
          ring
        simp only [nFc, hforce r0 hdist g, hmG, newtonField, one_mul, hpow3]
        have hDen : ‖c0 - r0‖ = D := rfl
        rw [hDen, hce, hvec, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
          smul_smul, h1mp]
        have h3 := mc0 (pnz 3 hD_pos.ne')
        congr 2
        · simp only [div_eq_mul_inv, neg_mul, mul_neg, neg_neg]
          trans (D ^ 3 * (D ^ 3)⁻¹) * (totalMass rhoK * (totalMass rhoK + mp)⁻¹)
          · ring
          · rw [h3, one_mul]
        · dsimp only [lam, q]; simp only [div_eq_mul_inv, one_mul, neg_mul, mul_neg, neg_neg,
            mul_inv]
          trans (D ^ 3 * (D ^ 3)⁻¹) * (mp * (totalMass rhoK + mp)⁻¹ *
            ((1 + w)⁻¹ * (sqrt (1 + w))⁻¹))
          · ring
          · rw [h3, one_mul]
      have hupar : inner ℝ (nFc rhoG r0 c0 g) e = 1 - lam + lam * ((1 + eps * t) * q) := by
        rw [hnf, ial, isl, isl, ial, isl, isn, he]; dsimp only [t]; ring
      have hfS : ‖nFc rhoG r0 c0 g‖ ^ 2 = 1 + (2 * lam * (1 - lam) * ((1 + eps * t) * q - 1) +
            lam ^ 2 * (1 / (1 + w) ^ 2 - 1)) := by
        have hq2 : q ^ 2 * (1 + w) = 1 / (1 + w) ^ 2 := by
          have hsq : ((1 + w) * sqrt (1 + w)) ^ 2 = (1 + w) ^ 3 := by
            rw [mul_pow, sq_sqrt haD.le]; ring
          dsimp only [q]; rw [div_pow, one_pow, hsq, one_div_mul_eq_div,
            div_eq_div_iff (pnz 3 haD.ne') (pnz 2 haD.ne')]; ring
        simp only [hnf, norm_add_sq_real, norm_smul, norm_eq_abs, he, mul_one,
          sq_abs, mul_pow, hnsq, isl, isr, iar, isn, icV (rotVec g u0) e]
        rw [show lam ^ 2 * q ^ 2 * (1 + w) = lam ^ 2 * (q ^ 2 * (1 + w)) by ring, hq2]
        dsimp only [t]; ring
      have hden : ‖nFc rhoG r0 c0 g‖ * sqrt ‖nFc rhoG r0 c0 g‖ =
          sqrt (‖nFc rhoG r0 c0 g‖ ^ 2) * sqrt (sqrt (‖nFc rhoG r0 c0 g‖ ^ 2)) := by
        rw [sqrt_sq (norm_nonneg _)]
      dsimp only [phi]; rw [hai t ht, hupar, hden, hfS]
    have hrad := (aCr mu hintG hnnG hsuppG haa zero_lt_one zero_lt_one
      (by positivity : 0 ≤ R0 + r + a) hdist).2
    have harch : (∫ g : SO3, (inner ℝ (nFc rhoG r0 c0 g) e /
          (‖nFc rhoG r0 c0 g‖ * sqrt ‖nFc rhoG r0 c0 g‖) - 1) ∂mu) =
        (1 / 2 : ℝ) * ∫ t in Icc (-1 : ℝ) 1, phi t := by
      simp_rw [heB]; simpa only [smul_eq_mul] using sAr mu u0 e hu0 he phi hdl
    have hel : Continuous (fun t : ℝ => sr6 (pSr lam t) eps) := by
      have hcS := pbSer_c lam
      dsimp only [sr6]; exact cAdd (cAdd (cAdd (cAdd (cAdd (cAdd (hcS 0) ((hcS 1).mul_const _))
        ((hcS 2).mul_const _)) ((hcS 3).mul_const _)) ((hcS 4).mul_const _))
        ((hcS 5).mul_const _)) ((hcS 6).mul_const _)
    have hfk : |(1 / 2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1, phi t) -
        (paintedBallC3 lam * eps ^ 4 + paintedBallC5 lam * eps ^ 6)| ≤
        200000000000 * eps ^ 7 := by
      rw [← pb_sint lam eps, ← mul_sub, ← isubR hdl.integrableOn_Icc hel.integrableOn_Icc,
        abs_mul, abs_of_pos one_half_pos]
      have hbd : |∫ t in Icc (-1 : ℝ) 1, (phi t - sr6 (pSr lam t) eps)| ≤
          2 * (200000000000 * eps ^ 7) := by
        rw [← norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
        calc (∫ t in Icc (-1 : ℝ) 1, ‖phi t - sr6 (pSr lam t) eps‖)
            ≤ ∫ _ in Icc (-1 : ℝ) 1, (200000000000 * eps ^ 7) := by
              refine setIntegral_mono_on (hdl.sub hel).norm.integrableOn_Icc
                (integrableOn_const (by rw [volume_Icc]; exact ENNReal.ofReal_ne_top))
                measurableSet_Icc fun t ht => ?_
              have hta : |t| ≤ 1 := abs_le.mpr ht
              rw [norm_eq_abs]; dsimp only [phi]; rw [hai t hta]
              exact (pb_ap6 hlam0.le hlam1.le he0 he1 hta).2.2
          _ = 2 * (200000000000 * eps ^ 7) := by
              rw [setIntegral_const, volume_real_Icc_of_le (by norm_num), smul_eq_mul]; ring
      linarith
    have hlhs : radialShift rhoG c0 r0 mu -
        (paintedBallC3 lam * a ^ 4 / D ^ 3 + paintedBallC5 lam * a ^ 6 / D ^ 5) =
        D * ((1 / 2 : ℝ) * (∫ t in Icc (-1 : ℝ) 1, phi t) -
          (paintedBallC3 lam * eps ^ 4 + paintedBallC5 lam * eps ^ 6)) := by
      have hpw (c : ℝ) (m : ℕ) : c * a ^ (m + 1) / D ^ m = D * (c * (a / D) ^ (m + 1)) := by
        have hDne := hD_pos.ne'
        rw [div_pow, div_eq_iff (pnz m hDne), show D * (c * (a ^ (m + 1) / D ^ (m + 1))) * D ^ m =
            c * (a ^ (m + 1) / D ^ (m + 1) * D ^ (m + 1)) by rw [pow_succ]; ring,
          div_mul_cancel₀ _ (pnz (m + 1) hDne)]
      rw [hrad, harch, hpw (paintedBallC3 lam) 3, hpw (paintedBallC5 lam) 5, ← mul_add, ← mul_sub]
    rw [hlhs, abs_mul, abs_of_pos hD_pos]
    calc D * _ ≤ D * (200000000000 * eps ^ 7) := mll hfk hD_pos.le
      _ = 200000000000 * a ^ 7 / D ^ 6 := by
          dsimp only [eps]; rw [div_pow, eq_div_iff (pnz 6 hD_pos.ne'),
            show D * (200000000000 * (a ^ 7 / D ^ 7)) * D ^ 6 =
              200000000000 * (a ^ 7 / D ^ 7 * D ^ 7) by ring,
            div_mul_cancel₀ _ (pnz 7 hD_pos.ne')]
  have haH : quadrupoleDipoleCoeff rhoG c0 = paintedBallC3 lam * a ^ 4 := by
    let e0 : Vec3 := eBs 0
    have hgh : ‖e0‖ = 1 := by simp only [e0, eBs, single, norm_single, norm_one]
    have hlim1 := ((universal_quadrupole_dipole_asymptotic mu rhoG 1 1 (R0 + r + a) c0
      hintG hnnG hsuppG haa zero_lt_one zero_lt_one (by positivity)).2.2.1 e0 hgh).2
    have hlim2 : Tendsto (fun D : ℝ => D ^ 3 * radialShift rhoG c0 (c0 - D • e0) mu)
        atTop (nhds (paintedBallC3 lam * a ^ 4)) := by
      let B : ℝ := |paintedBallC5 lam| * a ^ 6 + 200000000000 * a ^ 7; rw [Metric.tendsto_atTop]
      intro del hdel; refine ⟨max (max (R0 + r + a + 1) (16 * a + 1)) (B / del + 1), fun D hD => ?_⟩
      have hD1 : R0 + r + a + 1 ≤ D := ((le_max_left _ _).trans (le_max_left _ _)).trans hD
      have hD2 : 16 * a + 1 ≤ D := ((le_max_right _ _).trans (le_max_left _ _)).trans hD
      have hD3 : B / del + 1 ≤ D := (le_max_right _ _).trans hD
      have hDgt1 : 1 ≤ D := by linarith only [show 0 ≤ a from norm_nonneg _, hD2]
      have hDp : 0 < D := zero_lt_one.trans_le hDgt1
      have hDn : ‖c0 - (c0 - D • e0)‖ = D := by
        rw [sub_sub_cancel, norm_smul, norm_eq_abs, abs_of_pos hDp, hgh, mul_one]
      have hs := hsixth (c0 - D • e0) (by rw [hDn]; linarith only [hD1])
        (by rw [hDn]; linarith only [hD2])
      rw [hDn] at hs
      rw [dist_eq, show D ^ 3 * radialShift rhoG c0 (c0 - D • e0) mu - paintedBallC3 lam * a ^ 4 =
        D ^ 3 * (radialShift rhoG c0 (c0 - D • e0) mu -
          (paintedBallC3 lam * a ^ 4 / D ^ 3 + paintedBallC5 lam * a ^ 6 / D ^ 5)) +
        paintedBallC5 lam * a ^ 6 / D ^ 2 by
        have h3 := mul_div_cancel₀ (paintedBallC3 lam * a ^ 4) (pnz 3 hDp.ne')
        have h5 : D ^ 3 * (paintedBallC5 lam * a ^ 6 / D ^ 5) =
            paintedBallC5 lam * a ^ 6 / D ^ 2 := by
          rw [eq_div_iff (pnz 2 hDp.ne'), mul_comm (D ^ 3), mul_assoc, ← pow_add,
            div_mul_cancel₀ _ (pnz 5 hDp.ne')]
        linarith only [h3, h5]]
      refine lt_of_le_of_lt (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_pos (pow_pos hDp 3), abs_div, abs_mul,
        abs_of_pos (pow_pos had 6), abs_of_pos (pow_pos hDp 2)]
      have t1 : D ^ 3 * |radialShift rhoG c0 (c0 - D • e0) mu -
          (paintedBallC3 lam * a ^ 4 / D ^ 3 + paintedBallC5 lam * a ^ 6 / D ^ 5)| ≤
          200000000000 * a ^ 7 / D := by
        calc D ^ 3 * _ ≤ D ^ 3 * (200000000000 * a ^ 7 / D ^ 6) :=
              mll hs (pnn hDp.le 3)
          _ = 200000000000 * a ^ 7 / D ^ 3 := by
              rw [eq_div_iff (pnz 3 hDp.ne'), mul_comm (D ^ 3), mul_assoc, ← pow_add,
                div_mul_cancel₀ _ (pnz 6 hDp.ne')]
          _ ≤ 200000000000 * a ^ 7 / D := div_le_div_of_nonneg_left (by positivity) hDp
              (by simpa only [pow_one] using pow_le_pow_right₀ hDgt1 (by omega : 1 ≤ 3))
      have t2 : |paintedBallC5 lam| * a ^ 6 / D ^ 2 ≤ |paintedBallC5 lam| * a ^ 6 / D :=
        div_le_div_of_nonneg_left (by positivity) hDp
          (by simpa only [pow_one] using pow_le_pow_right₀ hDgt1 one_le_two)
      have t3 : B / D < del := by
        rw [div_lt_iff₀ hDp, mul_comm del D]
        exact (div_lt_iff₀ hdel).mp ((lt_add_one _).trans_le hD3)
      have t4 : 200000000000 * a ^ 7 / D + |paintedBallC5 lam| * a ^ 6 / D = B / D := by
        dsimp only [B]; rw [add_div, add_comm]
      exact lt_of_le_of_lt ((add_le_add t1 t2).trans_eq t4) t3
    exact tendsto_nhds_unique hlim1 hlim2
  exact ⟨haz, hintG, hnnG, hsuppG, hmG, haj, hlam0, hlam1, hcmK, hcmG, hforce, hsixth, haH⟩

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
  have had : 0 < ‖a0 - c0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
  have hcore1 := pb_core mu ha hR0 hR1 hsub one_pos one_pos hintK hnnK hsuppK hradK hmK
  have hcmK : centerOfMass rhoK = c0 := hcore1.2.2.2.2.2.2.2.2.1
  have hpart1 : centerOfMass rhoK = c0 ∧ ∀ r0 : Vec3, R1 < ‖c0 - r0‖ →
        (∀ g : SO3, effCenterOfGravity rhoK gConst mExt r0 c0 g = c0) ∧
        avgCenterOfGravity rhoK gConst mExt r0 c0 mu = c0 ∧
        radialShift rhoK c0 r0 mu = 0 := by
    refine ⟨hcmK, fun r0 hdist => ?_⟩
    have hinv := ((eff_cog_wellposed_force_avg_and_radial mu gConst mExt r0 hg hmE).2.1
      rhoK c0 R1 hintK hnnK hsuppK hmK hR1 hdist).2.2.2.2.2.2.2.2.2.2 hradK
    have hinv1 := ((eff_cog_wellposed_force_avg_and_radial mu 1 1 r0 zero_lt_one zero_lt_one).2.1
      rhoK c0 R1 hintK hnnK hsuppK hmK hR1 hdist).2.2.2.2.2.2.2.2.2.2 hradK
    exact ⟨hinv.1, hinv.2, by simp only [radialShift, hinv1.2, sub_self, inner_zero_left]⟩
  have hdd : paintedBallC3 (3 / 7 : ℝ) = 0 := by simp only [paintedBallC3]; norm_num
  have hcT : paintedBallC5 (3 / 7 : ℝ) = (108 / 12005 : ℝ) := by simp only [paintedBallC5]; norm_num
  have hbk : ∀ lam : ℝ, 0 < lam → lam < 3 / 7 → paintedBallC3 lam < 0 := fun lam h0 h1 => by
    simp only [paintedBallC3]; exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos h0)) (by linarith)) (by linarith)
  have hbu : ∀ lam : ℝ, 3 / 7 < lam → lam < 1 → 0 < paintedBallC3 lam := fun lam h0 h1 => by
    simp only [paintedBallC3]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))
      (by linarith)) (by linarith)
  refine ⟨hpart1, ⟨hdd, hcT, hbk, hbu⟩, fun r rhop hr hrhop => ?_, ?_⟩
  · obtain ⟨haz, hintG, hnnG, hsuppG, _, _, hlam0, hlam1, _, hcmG, _, hsixth, haH⟩ :=
      pb_core mu ha hR0 hR1 hsub hr hrhop hintK hnnK hsuppK hradK hmK
    let K := closedBall a0 R0; let rhoG := paintDensity K r rhoK rhop; let a := ‖a0 - c0‖
    let mp := rhop * (4 / 3 * pi * ((R0 + r) ^ 3 - R0 ^ 3)); let lam := mp / (totalMass rhoK + mp)
    have haa : 0 < totalMass rhoG := by
      have := (pb_core mu ha hR0 hR1 hsub hr hrhop hintK hnnK hsuppK hradK hmK).2.2.2.2
      linarith [this.1, this.2.1]
    have hlim5 : ∀ e : Vec3, ‖e‖ = 1 → Tendsto (fun D : ℝ => D ^ 5 *
            (radialShift rhoG c0 (c0 - D • e) mu - paintedBallC3 lam * a ^ 4 / D ^ 3))
          atTop (nhds (paintedBallC5 lam * a ^ 6)) := by
      intro e he; rw [Metric.tendsto_atTop]
      intro del hdel
      refine ⟨max (max (R0 + r + a + 1) (16 * a + 1))
        (200000000000 * a ^ 7 / del + 1), fun D hD => ?_⟩
      have hD1 : R0 + r + a + 1 ≤ D := ((le_max_left _ _).trans (le_max_left _ _)).trans hD
      have hD2 : 16 * a + 1 ≤ D := ((le_max_right _ _).trans (le_max_left _ _)).trans hD
      have hD3 : 200000000000 * a ^ 7 / del + 1 ≤ D := (le_max_right _ _).trans hD
      have hDp : 0 < D := by linarith
      have hDn : ‖c0 - (c0 - D • e)‖ = D := by
        rw [sub_sub_cancel, norm_smul, norm_eq_abs, abs_of_pos hDp, he, mul_one]
      have hs := hsixth (c0 - D • e) (by rw [hDn]; linarith only [hD1])
        (by rw [hDn]; linarith only [hD2])
      rw [hDn] at hs; rw [dist_eq, show D ^ 5 * (radialShift rhoG c0 (c0 - D • e) mu -
        paintedBallC3 lam * a ^ 4 / D ^ 3) - paintedBallC5 lam * a ^ 6 =
        D ^ 5 * (radialShift rhoG c0 (c0 - D • e) mu -
          (paintedBallC3 lam * a ^ 4 / D ^ 3 + paintedBallC5 lam * a ^ 6 / D ^ 5)) by
        symm; rw [mul_sub, mul_add, mul_div_cancel₀ _ (pnz 5 hDp.ne'),
          sub_add_eq_sub_sub, ← mul_sub],
        abs_mul, abs_of_pos (pow_pos hDp 5)]
      calc D ^ 5 * _ ≤ D ^ 5 * (200000000000 * a ^ 7 / D ^ 6) :=
            mll hs (pnn hDp.le 5)
        _ = 200000000000 * a ^ 7 / D := by
            rw [eq_div_iff hDp.ne', mul_comm (D ^ 5), mul_assoc, ← pow_succ,
              div_mul_cancel₀ _ (pnz 6 hDp.ne')]
        _ < del := by
          rw [div_lt_iff₀ hDp, mul_comm del D]
          exact (div_lt_iff₀ hdel).mp ((lt_add_one _).trans_le hD3)
    have hcrit : lam = 3 / 7 → ∀ e : Vec3, ‖e‖ = 1 → Tendsto
          (fun D : ℝ => (D ^ 5) • (avgCenterOfGravity rhoG gConst mExt (c0 - D • e) c0 mu - c0))
          atTop (nhds (((108 / 12005 : ℝ) * a ^ 6) • e)) := by
      intro hlam e he; have hsc := hlim5 e he; rw [hlam, hdd, hcT] at hsc
      simp only [zero_mul, zero_div, sub_zero] at hsc; refine (hsc.smul_const e).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (R0 + r + a + 1)] with D hD
      have hDp : 0 < D := by linarith
      have hsub' : c0 - (c0 - D • e) = D • e := sub_sub_cancel c0 (D • e)
      have hDn : ‖c0 - (c0 - D • e)‖ = D := by
        rw [hsub', norm_smul, norm_eq_abs, abs_of_pos hDp, he, mul_one]
      have hout : outwardUnit c0 (c0 - D • e) = e := by
        rw [outwardUnit, hDn, hsub', smul_smul, ic0 (hDp.ne'), one_smul]
      rw [(aCr mu hintG hnnG hsuppG haa hg hmE (by positivity)
        (by rw [hDn]; linarith)).1, hout, smul_smul]
    have hnonvan : ∃ D0 : ℝ, R0 + r + a < D0 ∧ ∀ r0 : Vec3, D0 ≤ ‖c0 - r0‖ →
        avgCenterOfGravity rhoG gConst mExt r0 c0 mu ≠ centerOfMass rhoK ∧
        (lam < 3 / 7 → radialShift rhoG c0 r0 mu < 0) ∧
        (3 / 7 ≤ lam → 0 < radialShift rhoG c0 r0 mu) := by
      by_cases hlam37 : lam = 3 / 7
      · let c5v : ℝ := (108 / 12005 : ℝ) * a ^ 6
        have hc5p : 0 < c5v := mul_pos (by norm_num) (pow_pos had 6)
        refine ⟨max (max (R0 + r + a + 1) (16 * a + 1)) (400000000000 * a ^ 7 / c5v + 1),
          lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _)), fun r0 hD => ?_⟩
        have hD1 : R0 + r + a + 1 ≤ ‖c0 - r0‖ :=
          ((le_max_left _ _).trans (le_max_left _ _)).trans hD
        have hD2 : 16 * a + 1 ≤ ‖c0 - r0‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hD
        have hD3 : 400000000000 * a ^ 7 / c5v + 1 ≤ ‖c0 - r0‖ := (le_max_right _ _).trans hD
        have hDp : 0 < ‖c0 - r0‖ := by linarith
        have hs := hsixth r0 (by linarith only [hD1]) (by linarith only [hD2])
        change |radialShift rhoG c0 r0 mu - (paintedBallC3 lam * a ^ 4 / ‖c0 - r0‖ ^ 3 +
          paintedBallC5 lam * a ^ 6 / ‖c0 - r0‖ ^ 5)| ≤ _ at hs
        rw [hlam37, hdd, hcT] at hs; simp only [zero_mul, zero_div, zero_add] at hs
        have hhalf : 200000000000 * a ^ 7 / ‖c0 - r0‖ ^ 6 < c5v / (2 * ‖c0 - r0‖ ^ 5) := by
          rw [div_lt_div_iff₀ (pow_pos hDp 6) (mul_pos two_pos (pow_pos hDp 5))]
          have hlt : 400000000000 * a ^ 7 < ‖c0 - r0‖ * c5v :=
        (div_lt_iff₀ hc5p).mp (by linarith only [hD3])
          linarith only [mul_lt_mul_of_pos_right hlt (pow_pos hDp 5)]
        have hbq : 0 < radialShift rhoG c0 r0 mu := by
          have hlo := (abs_le.mp hs).1
          have : 0 < c5v / (2 * ‖c0 - r0‖ ^ 5) := div_pos hc5p (mul_pos two_pos (pow_pos hDp 5))
          have : c5v / ‖c0 - r0‖ ^ 5 - c5v / (2 * ‖c0 - r0‖ ^ 5) =
              c5v / (2 * ‖c0 - r0‖ ^ 5) := by rw [mul_comm (2 : ℝ), ← div_div]; ring
          dsimp only [c5v] at *; linarith
        refine ⟨fun heq => ?_, fun hlt => absurd hlam37 (ne_of_lt hlt), fun _ => hbq⟩
        rw [hcmK] at heq
        have hcol := (aCr mu hintG hnnG hsuppG haa hg hmE
          (by positivity) (by linarith)).1
        rw [heq, sub_self] at hcol
        have he1 : ‖outwardUnit c0 r0‖ = 1 := by
          simp only [outwardUnit, norm_smul, norm_eq_abs, abs_inv, abs_of_pos hDp, ic0 (hDp.ne')]
        have := congr_arg norm hcol.symm
        rw [norm_zero, norm_smul, he1, mul_one, norm_eq_abs, abs_eq_zero] at this; linarith
      · have hfy : quadrupoleDipoleCoeff rhoG c0 ≠ 0 := by
          rw [haH]; refine mul_ne_zero ?_ (pnz 4 (had.ne'))
          rcases lt_or_gt_of_ne hlam37 with hlt | hgt
          · exact ne_of_lt (hbk lam hlam0 hlt)
          · exact ne_of_gt (hbu lam hgt hlam1)
        obtain ⟨D0, hD0, hD0_prop⟩ := (universal_quadrupole_dipole_asymptotic mu rhoG gConst mExt
          (R0 + r + a) c0 hintG hnnG hsuppG haa hg hmE (by positivity)).2.2.2.2 hfy
        refine ⟨D0, hD0, fun r0 hD => ?_⟩
        obtain ⟨hne, hpos, hneg⟩ := hD0_prop r0 hD
        refine ⟨hcmK ▸ hne, fun hlt => hneg (by
            rw [haH]; exact mul_neg_of_neg_of_pos (hbk lam hlam0 hlt) (pow_pos had 4)),
          fun hge => hpos (by
            rw [haH]; exact mul_pos (hbu lam (lt_of_le_of_ne hge (Ne.symm hlam37)) hlam1)
              (pow_pos had 4))⟩
    exact ⟨haz, hcmG, haH, hsixth, hlim5, hcrit, hnonvan⟩
  · intro rhop hrhop; let target : ℝ := R0 ^ 3 + 9 * totalMass rhoK / (16 * pi * rhop)
    have hdv : 0 < 9 * totalMass rhoK / (16 * pi * rhop) := by positivity
    have haq : 0 < target := add_pos (pow_pos hR0 3) hdv
    let rStar : ℝ := target ^ ((1 : ℝ) / 3) - R0
    have hcube : (R0 + rStar) ^ 3 = target := by
      simp only [rStar, add_sub_cancel, ← rpow_natCast, ← rpow_mul haq.le]; norm_num
    have haL : 0 < rStar := by
      have hlt : R0 ^ 3 < (R0 + rStar) ^ 3 := by rw [hcube]; dsimp only [target]; linarith
      by_contra hle
      have : (R0 + rStar) ^ 3 ≤ R0 ^ 3 := by
        by_cases h0 : 0 ≤ R0 + rStar
        · exact pl0 h0 (by linarith) 3
        · exact (Odd.pow_nonpos ⟨1, rfl⟩ (le_of_not_ge h0)).trans (pnn hR0.le 3)
      linarith
    have hfM : rhop * (4 / 3 * pi * ((R0 + rStar) ^ 3 - R0 ^ 3)) =
        (3 / 4 : ℝ) * totalMass rhoK := by
      rw [hcube]; dsimp only [target]; rw [add_sub_cancel_left]
      simp only [div_eq_mul_inv, mul_inv]
      trans (rhop * rhop⁻¹) * (pi * pi⁻¹) * (3 * 4⁻¹ * totalMass rhoK)
      · ring
      · rw [mc0 hrhop.ne', mc0 pi_pos.ne', one_mul, one_mul]
    have heL : (rhop * (4 / 3 * pi * ((R0 + rStar) ^ 3 - R0 ^ 3))) /
        (totalMass rhoK + rhop * (4 / 3 * pi * ((R0 + rStar) ^ 3 - R0 ^ 3))) = 3 / 7 := by
      rw [hfM, show totalMass rhoK + 3 / 4 * totalMass rhoK = 7 / 4 * totalMass rhoK by ring,
        div_eq_div_iff (mul_ne_zero (by norm_num) hmK.ne') (by norm_num)]; ring
    refine ⟨rStar, ⟨haL, hcube, heL⟩, fun r' ⟨hr'p, hc', _⟩ => ?_⟩
    have heq : (R0 + r') ^ 3 = (R0 + rStar) ^ 3 := hc'.trans hcube.symm
    have hfac : (r' - rStar) * ((R0 + r') ^ 2 + (R0 + r') * (R0 + rStar) + (R0 + rStar) ^ 2) =
        0 := by linarith
    have hpos2 : 0 < (R0 + r') ^ 2 + (R0 + r') * (R0 + rStar) + (R0 + rStar) ^ 2 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (hpos2.ne'))

/-! ### 7: Uniform spray-painted hemisphere and Steiner-point drift -/
private def dk2 (R : ℝ) : Set (ℝ × ℝ) := {xy : ℝ × ℝ | xy.1 ^ 2 + xy.2 ^ 2 ≤ R ^ 2}
private lemma meas_d2 (R : ℝ) : MeasurableSet (dk2 R) :=
  (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
private lemma cpt_d2 {R : ℝ} (hR : 0 ≤ R) : IsCompact (dk2 R) := by
  refine isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const, ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨R, fun xy hxy => ?_⟩
  rw [Prod.norm_def, max_le_iff]
  have h1 : |xy.1| ≤ R := by
    rw [← sqrt_sq_eq_abs, ← sqrt_sq hR]
    exact sqrt_le_sqrt (le_trans (le_add_of_nonneg_right (s0n xy.2)) hxy)
  have h2 : |xy.2| ≤ R := by
    rw [← sqrt_sq_eq_abs, ← sqrt_sq hR]
    exact sqrt_le_sqrt (le_trans (le_add_of_nonneg_left (s0n xy.1)) hxy)
  exact ⟨by simpa only [norm_eq_abs] using h1, by simpa only [norm_eq_abs] using h2⟩
private lemma d2_int {R : ℝ} (hR : 0 ≤ R) : (∫ _ in dk2 R, (1 : ℝ)) = pi * R ^ 2 ∧
    (∫ xy in dk2 R, (xy.1 ^ 2 + xy.2 ^ 2)) = pi / 2 * R ^ 4 ∧
    (∫ xy in dk2 R, xy.1) = 0 ∧
    (∫ xy in dk2 R, xy.2) = 0 ∧
    (∫ xy in dk2 R, xy.1 * xy.2) = 0 ∧
    (∫ xy in dk2 R, xy.1 ^ 2) = pi / 4 * R ^ 4 ∧
    (∫ xy in dk2 R, xy.2 ^ 2) = pi / 4 * R ^ 4 := by
  have hmD : MeasurableSet (dk2 R) := meas_d2 R; have hcD : IsCompact (dk2 R) := cpt_d2 hR
  have hrad : ∀ k : ℕ, (∫ xy in dk2 R, (xy.1 ^ 2 + xy.2 ^ 2) ^ k) =
      2 * pi * (R ^ (2 * k + 2) / ((2 * k + 2 : ℕ) : ℝ)) := fun k => by
    rw [← iiR hmD, int_r2]
    have hcongr : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-pi) pi,
        p.1 • indicator (dk2 R) (fun xy : ℝ × ℝ => (xy.1 ^ 2 + xy.2 ^ 2) ^ k)
          (p.1 * cos p.2, p.1 * sin p.2) =
          indicator (Ioc (0 : ℝ) R) (fun s : ℝ => s ^ (2 * k + 1)) p.1 * (1 : ℝ) := by
      rintro ⟨s, th⟩ ⟨hs, _⟩; have hs0 : 0 < s := hs
      have hsq : (s * cos th) ^ 2 + (s * sin th) ^ 2 = s ^ 2 := by
        have := sin_sq_add_cos_sq th
        calc (s * cos th) ^ 2 + (s * sin th) ^ 2 = s ^ 2 * (sin th ^ 2 + cos th ^ 2) := by ring
          _ = s ^ 2 := by rw [this, mul_one]
      have hmem : (s * cos th, s * sin th) ∈ dk2 R ↔ s ≤ R := by
        change (s * cos th) ^ 2 + (s * sin th) ^ 2 ≤ R ^ 2 ↔ s ≤ R; rw [hsq]
        exact ⟨fun h => by simpa only [sqrt_sq hs0.le, sqrt_sq hR] using sqrt_le_sqrt h,
          fun h => pl0 hs0.le h 2⟩
      rw [mul_one, smul_eq_mul]
      by_cases hle : s ≤ R
      · dsimp only
        rw [indicator_of_mem (hmem.mpr hle), indicator_of_mem (show s ∈ Ioc 0 R from ⟨hs0, hle⟩),
          hsq, ← pow_mul, mul_comm s, ← pow_succ]
      · rw [indicator_of_notMem (mt hmem.mp hle),
          indicator_of_notMem (fun h : s ∈ Ioc 0 R => hle h.2), mul_zero]
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict,
      integral_prod_mul (fun s : ℝ => indicator (Ioc 0 R) (fun u => u ^ (2 * k + 1)) s)
        (fun _ : ℝ => (1 : ℝ))]
    have hth : (∫ _ : ℝ in Ioo (-pi) pi, (1 : ℝ)) = 2 * pi := by
      rw [scR, mul_one, volume_real_Ioo,
        max_eq_left (by linarith [pi_pos])]; ring
    have hsub : Ioc (0 : ℝ) R ⊆ Ioi (0 : ℝ) := fun _ hx => hx.1
    have hfX : (∫ s in Ioi (0 : ℝ), indicator (Ioc (0 : ℝ) R) (fun u : ℝ => u ^ (2 * k + 1)) s) =
        R ^ (2 * k + 2) / ((2 * k + 2 : ℕ) : ℝ) := by
      rw [iiR measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr hsub, ← integral_of_le hR]
      have hftc := integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => u ^ (2 * k + 2) / ((2 * k + 2 : ℕ) : ℝ))
        (f' := fun u : ℝ => u ^ (2 * k + 1))
        (fun u _ => by
          have hne : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hd := (hasDerivAt_pow (2 * k + 2) u).div_const ((2 * k + 2 : ℕ) : ℝ)
          have hk : 2 * k + 2 - 1 = 2 * k + 1 := by omega
          rwa [hk, mul_div_cancel_left₀ _ hne] at hd)
        ((continuous_pow (2 * k + 1)).intervalIntegrable 0 R)
      rw [hftc, zero_pow (by omega), zero_div, sub_zero]
    rw [hfX, hth, mul_comm]
  have h1 : (∫ xy in dk2 R, (1 : ℝ)) = pi * R ^ 2 := by
    have := hrad 0; simp only [pow_zero, Nat.mul_zero, zero_add, Nat.cast_ofNat] at this; linarith
  have hr2 : (∫ xy in dk2 R, (xy.1 ^ 2 + xy.2 ^ 2)) = pi / 2 * R ^ 4 := by
    have := hrad 1; simp only [pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at this
    linarith
  let flipX : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  have hmpX : MeasurePreserving flipX volume volume := (Measure.measurePreserving_neg volume).prod
      (MeasurePreserving.id volume)
  have hoddX : ∀ f : ℝ × ℝ → ℝ, (∀ u v : ℝ, f (-u, v) = -f (u, v)) →
      (∫ xy in dk2 R, f xy) = 0 := fun f hodd => by
    have hself : (∫ xy in dk2 R, f xy) = -(∫ xy in dk2 R, f xy) := by
      conv_lhs => rw [← iiR hmD, ← hmpX.integral_comp flipX.measurableEmbedding]
      have hfn : (fun xy : ℝ × ℝ => indicator (dk2 R) f (flipX xy)) =
          fun xy : ℝ × ℝ => -indicator (dk2 R) f xy := funext fun ⟨u, v⟩ => by
        have hiff : (-u, v) ∈ dk2 R ↔ (u, v) ∈ dk2 R := by
          change (-u) ^ 2 + v ^ 2 ≤ R ^ 2 ↔ u ^ 2 + v ^ 2 ≤ R ^ 2; rw [neg_sq]
        change indicator (dk2 R) f (-u, v) = -indicator (dk2 R) f (u, v)
        by_cases h : (u, v) ∈ dk2 R
        · rw [indicator_of_mem (hiff.mpr h), indicator_of_mem h, hodd]
        · rw [indicator_of_notMem (mt hiff.mp h), indicator_of_notMem h, neg_zero]
      simp_rw [hfn]; rw [integral_neg, iiR hmD]
    linarith
  have hx1 : (∫ xy in dk2 R, xy.1) = 0 := hoddX Prod.fst (fun _ _ => rfl)
  have hxy : (∫ xy in dk2 R, xy.1 * xy.2) = 0 :=
    hoddX (fun xy => xy.1 * xy.2) (fun u v => neg_mul u v)
  let swapP : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.prodComm
  have hmpS : MeasurePreserving swapP volume volume := Measure.measurePreserving_swap
  have hswap : ∀ f : ℝ × ℝ → ℝ,
      (∫ xy in dk2 R, f (xy.2, xy.1)) = ∫ xy in dk2 R, f xy := fun f => by
    rw [← iiR hmD, ← hmpS.integral_comp swapP.measurableEmbedding]
    have hfn : (fun xy : ℝ × ℝ => indicator (dk2 R) (fun p => f (p.2, p.1)) (swapP xy)) =
        indicator (dk2 R) f := funext fun ⟨u, v⟩ => by
      have hiff : (v, u) ∈ dk2 R ↔ (u, v) ∈ dk2 R := by
        change v ^ 2 + u ^ 2 ≤ R ^ 2 ↔ u ^ 2 + v ^ 2 ≤ R ^ 2; rw [add_comm]
      change indicator (dk2 R) (fun p => f (p.2, p.1)) (v, u) = indicator (dk2 R) f (u, v)
      by_cases h : (u, v) ∈ dk2 R
      · rw [indicator_of_mem (hiff.mpr h), indicator_of_mem h]
      · rw [indicator_of_notMem (mt hiff.mp h), indicator_of_notMem h]
    rw [hfn, iiR hmD]
  have hy1 : (∫ xy in dk2 R, xy.2) = 0 := (hswap Prod.fst).trans hx1
  have hhA : (∫ xy in dk2 R, xy.2 ^ 2) = ∫ xy in dk2 R, xy.1 ^ 2 := hswap (fun p => p.1 ^ 2)
  have hsum : (∫ xy in dk2 R, (xy.1 ^ 2 + xy.2 ^ 2)) =
      (∫ xy in dk2 R, xy.1 ^ 2) + ∫ xy in dk2 R, xy.2 ^ 2 :=
    iaddR ((continuous_fst.pow 2).continuousOn.integrableOn_compact hcD)
      ((continuous_snd.pow 2).continuousOn.integrableOn_compact hcD)
  exact ⟨h1, hr2, hx1, hy1, hxy, by linarith, by linarith⟩
private lemma semi_tr {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r, sqrt (r ^ 2 - s ^ 2)) = pi / 4 * r ^ 2 ∧
    (∫ s in (0 : ℝ)..r, s * sqrt (r ^ 2 - s ^ 2)) = 1 / 3 * r ^ 3 ∧
    (∫ s in (0 : ℝ)..r, s ^ 2 * sqrt (r ^ 2 - s ^ 2)) = pi / 16 * r ^ 4 := by
  have hsub : ∀ k : ℕ, (∫ s in (0 : ℝ)..r, s ^ k * sqrt (r ^ 2 - s ^ 2)) =
      r ^ (k + 2) * ∫ t in (0 : ℝ)..(pi / 2), sin t ^ k * cos t ^ 2 := fun k => by
    have hcomp := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := pi / 2)
      (f := fun t : ℝ => r * sin t) (f' := fun t : ℝ => r * cos t)
      (g := fun s : ℝ => s ^ k * sqrt (r ^ 2 - s ^ 2))
      (fun t _ => (hasDerivAt_sin t).const_mul r)
      (continuous_const.mul continuous_cos).continuousOn
      ((continuous_pow k).mul ((continuous_const.sub (continuous_pow 2)).sqrt))
    simp only [sin_zero, mul_zero, sin_pi_div_two, mul_one] at hcomp
    rw [← hcomp, ← ivm]
    refine ivcg fun t ht => ?_
    rw [uIcc_of_le (by positivity)] at ht
    have hc0 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, ht.1], ht.2⟩
    have hsq : r ^ 2 - (r * sin t) ^ 2 = (r * cos t) ^ 2 := by
      have := sin_sq_add_cos_sq t
      calc r ^ 2 - (r * sin t) ^ 2 = r ^ 2 * (1 - sin t ^ 2) := by ring
        _ = r ^ 2 * cos t ^ 2 := by congr 1; linarith
        _ = (r * cos t) ^ 2 := by ring
    dsimp only [comp_def]; rw [hsq, sqrt_sq (mnn hr hc0)]; ring
  have hi0 : (∫ t in (0 : ℝ)..(pi / 2), cos t ^ 2) = pi / 4 := by
    rw [integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x / 2 + sin x * cos x / 2) (f' := fun x : ℝ => cos x ^ 2)
      (fun t _ => by
        have hd := ((hasDerivAt_id t).div_const 2).add
          (((hasDerivAt_sin t).mul (hasDerivAt_cos t)).div_const 2)
        have ha : (1 : ℝ) / 2 + (cos t * cos t + sin t * -sin t) / 2 = cos t ^ 2 := by
          linarith [sin_sq_add_cos_sq t]
        rwa [ha] at hd) ((continuous_cos.pow 2).intervalIntegrable 0 (pi / 2)),
      sin_zero, cos_pi_div_two]; ring
  have hi1 : (∫ t in (0 : ℝ)..(pi / 2), sin t * cos t ^ 2) = 1 / 3 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -(cos x ^ 3 / 3))
      (f' := fun x : ℝ => sin x * cos x ^ 2) (fun t _ => by
        have hd := (((hasDerivAt_cos t).pow 3).div_const 3).neg
        have ha : -(((3 : ℕ) : ℝ) * cos t ^ (3 - 1) * -sin t / 3) = sin t * cos t ^ 2 := by
          norm_num; ring
        rwa [ha] at hd)
      ((continuous_sin.mul (continuous_cos.pow 2)).intervalIntegrable 0 (pi / 2)),
      cos_zero, cos_pi_div_two]; ring
  have hi2 : (∫ t in (0 : ℝ)..(pi / 2), sin t ^ 2 * cos t ^ 2) = pi / 16 := by
    rw [integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x / 8 - (sin x * cos x ^ 3 - sin x ^ 3 * cos x) / 8)
      (f' := fun x : ℝ => sin x ^ 2 * cos x ^ 2) (fun t _ => by
        have h1 := (hasDerivAt_sin t).mul ((hasDerivAt_cos t).pow 3)
        have h2 := ((hasDerivAt_sin t).pow 3).mul (hasDerivAt_cos t)
        have hd := ((hasDerivAt_id t).div_const 8).sub ((h1.sub h2).div_const 8)
        have hsq1 : (sin t ^ 2 + cos t ^ 2) ^ 2 = 1 := by rw [sin_sq_add_cos_sq t, one_pow]
        have hid' : (1 : ℝ) / 8 - (cos t * cos t ^ 3 + sin t * (3 * cos t ^ 2 * -sin t) -
            (3 * sin t ^ 2 * cos t * cos t + sin t ^ 3 * -sin t)) / 8 =
            (1 - (sin t ^ 2 + cos t ^ 2) ^ 2) / 8 + sin t ^ 2 * cos t ^ 2 := by ring
        have ha : (1 : ℝ) / 8 -
            (cos t * cos t ^ 3 + sin t * (((3 : ℕ) : ℝ) * cos t ^ (3 - 1) * -sin t) -
            (((3 : ℕ) : ℝ) * sin t ^ (3 - 1) * cos t * cos t + sin t ^ 3 * -sin t)) / 8 =
            sin t ^ 2 * cos t ^ 2 := by norm_num; rw [hsq1] at hid'; linarith
        dsimp only [Pi.pow_apply] at hd; rwa [ha] at hd)
      (((continuous_sin.pow 2).mul (continuous_cos.pow 2)).intervalIntegrable 0 (pi / 2)),
      sin_zero, cos_pi_div_two]; ring
  refine ⟨?_, ?_, ?_⟩
  · have h := hsub 0; simp only [pow_zero, one_mul, zero_add] at h; rw [h, hi0]; ring
  · have h := hsub 1; simp only [pow_one] at h; rw [h, hi1]; ring
  · have h := hsub 2; rw [h, hi2]; ring
private lemma pi_bds : (8 / 3 : ℝ) ≤ pi ∧ pi ≤ (10 / 3 : ℝ) := by
  have hi0 := (semi_tr zero_le_one).1; simp only [one_pow, mul_one] at hi0
  have hcf : IntervalIntegrable (fun s : ℝ => sqrt (1 - s ^ 2)) volume 0 1 :=
    ((continuous_const.sub (continuous_pow 2)).sqrt).intervalIntegrable 0 1
  have hc1 : IntervalIntegrable (fun s : ℝ => 1 - s ^ 2) volume 0 1 :=
    (continuous_const.sub (continuous_pow 2)).intervalIntegrable 0 1
  have hc2 : IntervalIntegrable (fun s : ℝ => 1 - s ^ 2 / 2) volume 0 1 :=
    (continuous_const.sub ((continuous_pow 2).div_const 2)).intervalIntegrable 0 1
  have hhF : (∫ s in (0 : ℝ)..1, (1 - s ^ 2)) ≤ ∫ s in (0 : ℝ)..1, sqrt (1 - s ^ 2) :=
    integral_mono_on zero_le_one hc1 hcf fun s ⟨hs0, hs1⟩ => by
      have hs2 : s ^ 2 ≤ 1 := (pl0 hs0 hs1 2).trans_eq (one_pow 2)
      exact Real.le_sqrt_of_sq_le ((sq (1 - s ^ 2)).symm ▸
        mul_le_of_le_one_left (sub_nonneg.mpr hs2) (sub_le_self 1 (s0n s)))
  have hhD : (∫ s in (0 : ℝ)..1, sqrt (1 - s ^ 2)) ≤ ∫ s in (0 : ℝ)..1, (1 - s ^ 2 / 2) :=
    integral_mono_on zero_le_one hcf hc2 fun s ⟨hs0, hs1⟩ => by
      have hs2 : s ^ 2 ≤ 1 := (pl0 hs0 hs1 2).trans_eq (one_pow 2)
      exact Real.sqrt_le_iff.mpr ⟨by linarith only [hs2], by linarith only [s0n (s ^ 2)]⟩
  have hev1 : (∫ s in (0 : ℝ)..1, (1 - s ^ 2)) = 2 / 3 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => s - s ^ 3 / 3)
      (fun s _ => by
        have hd := (hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 3)
        have ha : (1 : ℝ) - ((3 : ℕ) : ℝ) * s ^ (3 - 1) / 3 = 1 - s ^ 2 := by norm_num
        rwa [ha] at hd) hc1]
    norm_num
  have hev2 : (∫ s in (0 : ℝ)..1, (1 - s ^ 2 / 2)) = 5 / 6 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => s - s ^ 3 / 6)
      (fun s _ => by
        have hd := (hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)
        have ha : (1 : ℝ) - ((3 : ℕ) : ℝ) * s ^ (3 - 1) / 6 = 1 - s ^ 2 / 2 := by ring
        rwa [ha] at hd) hc2]
    norm_num
  exact ⟨by linarith, by linarith⟩
private lemma hemi_pr :
    Convex ℝ unitHemisphere ∧ IsCompact unitHemisphere ∧ (interior unitHemisphere).Nonempty ∧
    (0 : Vec3) ∈ unitHemisphere ∧ paintBody unitHemisphere 0 = unitHemisphere := by
  have hconv : Convex ℝ unitHemisphere := (convex_closedBall (0 : Vec3) 1).inter
      (convex_halfSpace_ge ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2).isLinear) 0)
  have hclosed : IsClosed unitHemisphere :=
    isClosed_closedBall.inter (isClosed_le continuous_const (cAp 2))
  have hcpt : IsCompact unitHemisphere :=
    (kCB (0 : Vec3) 1).of_isClosed_subset hclosed fun _ hx => hx.1
  have hint : (interior unitHemisphere).Nonempty := by
    refine ⟨v3M 0 0 (1 / 2), mem_interior.mpr ⟨ball (v3M 0 0 (1 / 2)) (1 / 4),
      fun x hx => ?_, isOpen_ball, mem_ball_self (by norm_num)⟩⟩
    rw [mem_ball, dist_eq_norm] at hx
    have h0 : ‖v3M 0 0 (1 / 2)‖ = 1 / 2 := by
      rw [← sqrt_sq (norm_nonneg _), v3_nsq]
      simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val]
      rw [show (0 : ℝ) ^ 2 + 0 ^ 2 + (1 / 2) ^ 2 = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
    have hle1 : ‖x‖ ≤ 1 := by
      have := norm_add_le (x - v3M 0 0 (1 / 2)) (v3M 0 0 (1 / 2))
      rw [sub_add_cancel, h0] at this; linarith
    have hz : |x 2 - 1 / 2| ≤ ‖x - v3M 0 0 (1 / 2)‖ := by
      have := PiLp.norm_apply_le (x - v3M 0 0 (1 / 2)) 2
      simpa only [sub_apply, v3M, v3_app, cons_val, norm_eq_abs] using this
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hle1,
      by linarith [(abs_le.mp hz).1]⟩
  have h0m : (0 : Vec3) ∈ unitHemisphere := ⟨mem_closedBall_self zero_le_one, le_rfl⟩
  have hp0 : paintBody unitHemisphere 0 = unitHemisphere := by
    rw [pBm hclosed le_rfl]
    ext x; simp only [minkowskiSum, closedBall_zero, mem_singleton_iff, exists_eq_left, add_zero]
    exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  exact ⟨hconv, hcpt, hint, h0m, hp0⟩
private noncomputable def hRad (r z : ℝ) : ℝ :=
  if 0 ≤ z then sqrt ((1 + r) ^ 2 - z ^ 2) else 1 + sqrt (r ^ 2 - z ^ 2)
private lemma pB_hemi_mem {r : ℝ} (hr : 0 ≤ r) (x : Vec3) : x ∈ paintBody unitHemisphere r ↔
      -r ≤ x 2 ∧ x 2 ≤ 1 + r ∧ (x 0, x 1) ∈ dk2 (hRad r (x 2)) := by
  rw [pBm hemi_pr.2.1.isClosed hr]
  constructor
  · rintro ⟨y, ⟨hyB, hy2⟩, w, hwB, rfl⟩; rw [mem_closedBall, dist_zero_right] at hyB hwB
    have hysq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ 1 := by
      rw [← v3_nsq]; simpa using pl0 (norm_nonneg y) hyB 2
    have hwsq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ r ^ 2 := by
      rw [← v3_nsq]; exact pl0 (norm_nonneg w) hwB 2
    by_cases hz : 0 ≤ (y + w) 2
    · have hnr : ‖y + w‖ ≤ 1 + r := (norm_add_le y w).trans (add_le_add hyB hwB)
      have hsq : (y + w) 0 ^ 2 + (y + w) 1 ^ 2 + (y + w) 2 ^ 2 ≤ (1 + r) ^ 2 := by
        rw [← v3_nsq]; exact pl0 (norm_nonneg _) hnr 2
      have h2le : (y + w) 2 ≤ 1 + r := by
        rw [← sqrt_sq hz, ← sqrt_sq (show 0 ≤ 1 + r by linarith)]
        exact sqrt_le_sqrt (by linarith [s0n ((y + w) 0), s0n ((y + w) 1)])
      refine ⟨by linarith, h2le, ?_⟩
      change (y + w) 0 ^ 2 + (y + w) 1 ^ 2 ≤ (hRad r ((y + w) 2)) ^ 2
      have hnn : 0 ≤ (1 + r) ^ 2 - (y + w) 2 ^ 2 := by linarith [s0n ((y + w) 0), s0n ((y + w) 1)]
      rw [hRad, if_pos hz, sq_sqrt hnn]; linarith
    · have hzn : (y + w) 2 < 0 := lt_of_not_ge hz
      have hw2 : w 2 ≤ (y + w) 2 := by simp only [add_apply] at hzn ⊢; linarith
      have hw2sq : (y + w) 2 ^ 2 ≤ w 2 ^ 2 := by
        rw [← neg_sq ((y + w) 2), ← neg_sq (w 2)]
        exact pl0 (by linarith) (by linarith) 2
      have hmr : -r ≤ (y + w) 2 := by
        have : -(y + w) 2 ≤ r := by
          rw [← sqrt_sq (by linarith : 0 ≤ -(y + w) 2), ← sqrt_sq hr]
          exact sqrt_le_sqrt (by rw [neg_sq]; linarith [s0n (w 0), s0n (w 1)])
        linarith
      have hyr : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by linarith [s0n (y 2)]
      have hwr : w 0 ^ 2 + w 1 ^ 2 ≤ r ^ 2 - (y + w) 2 ^ 2 := by linarith
      have hcs : y 0 * w 0 + y 1 * w 1 ≤ sqrt (y 0 ^ 2 + y 1 ^ 2) * sqrt (w 0 ^ 2 + w 1 ^ 2) := by
        by_cases hneg : y 0 * w 0 + y 1 * w 1 ≤ 0
        · exact hneg.trans (by positivity)
        · have hnn' : 0 ≤ y 0 * w 0 + y 1 * w 1 := le_of_not_ge hneg
          rw [← sqrt_sq hnn', ← sqrt_mul (add_nonneg (s0n _) (s0n _))]
          exact sqrt_le_sqrt (by linarith [s0n (y 0 * w 1 - y 1 * w 0)])
      have hprod : sqrt (y 0 ^ 2 + y 1 ^ 2) * sqrt (w 0 ^ 2 + w 1 ^ 2) ≤
          sqrt (r ^ 2 - (y + w) 2 ^ 2) := by
        have h1 : sqrt (y 0 ^ 2 + y 1 ^ 2) ≤ 1 := by rw [← sqrt_one]; exact sqrt_le_sqrt hyr
        exact (mul_le_mul h1 (sqrt_le_sqrt hwr) (sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
      refine ⟨hmr, by linarith, ?_⟩
      change (y + w) 0 ^ 2 + (y + w) 1 ^ 2 ≤ (hRad r ((y + w) 2)) ^ 2
      rw [hRad, if_neg hz]; simp only [add_apply]
      have husq := sq_sqrt (show 0 ≤ r ^ 2 - (y 2 + w 2) ^ 2 by
        simp only [add_apply] at hwr; linarith [s0n (w 0), s0n (w 1)])
      simp only [add_apply] at hwr hprod hcs; linarith [sqrt_nonneg (r ^ 2 - (y 2 + w 2) ^ 2)]
  · rintro ⟨hlo, hhi, hdisk⟩; by_cases hz : 0 ≤ x 2
    · change x 0 ^ 2 + x 1 ^ 2 ≤ (hRad r (x 2)) ^ 2 at hdisk
      rw [hRad, if_pos hz, sq_sqrt (sub_nonneg.mpr (pl0 hz hhi 2))] at hdisk
      have hnx : ‖x‖ ≤ 1 + r := by
        rw [← sqrt_sq (norm_nonneg x), ← sqrt_sq (by linarith : 0 ≤ 1 + r), v3_nsq]
        exact sqrt_le_sqrt (by linarith)
      have h1r : 0 < 1 + r := by linarith
      refine ⟨(1 / (1 + r)) • x, ⟨?_, ?_⟩, (r / (1 + r)) • x, ?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, norm_eq_abs,
          abs_of_pos (by positivity), one_div]
        exact (inv_mul_le_iff₀ h1r).mpr (by linarith)
      · rw [smul_apply, smul_eq_mul]; exact mnn (by positivity) hz
      · rw [mem_closedBall, dist_zero_right, norm_smul, norm_eq_abs,
          abs_of_nonneg (div_nonneg hr h1r.le), div_mul_eq_mul_div, div_le_iff₀ h1r]
        exact mll hnx hr
      · rw [← add_smul, ← add_div, div_self h1r.ne', one_smul]
    · change x 0 ^ 2 + x 1 ^ 2 ≤ (hRad r (x 2)) ^ 2 at hdisk; rw [hRad, if_neg hz] at hdisk
      have hzn : x 2 < 0 := lt_of_not_ge hz; have hr2 : 0 ≤ r ^ 2 - x 2 ^ 2 := by
        rw [← neg_sq (x 2)]; exact sub_nonneg.mpr (pl0 (by linarith) (by linarith) 2)
      let rho : ℝ := sqrt (x 0 ^ 2 + x 1 ^ 2); have hrho0 : 0 ≤ rho := sqrt_nonneg _
      have hbe : rho ^ 2 = x 0 ^ 2 + x 1 ^ 2 := sq_sqrt (by positivity)
      have hhg : rho ≤ 1 + sqrt (r ^ 2 - x 2 ^ 2) := by
        rw [← sqrt_sq (by positivity : 0 ≤ 1 + sqrt (r ^ 2 - x 2 ^ 2))]; exact sqrt_le_sqrt hdisk
      by_cases h1 : rho ≤ 1
      · refine ⟨v3M (x 0) (x 1) 0, ⟨?_, ?_⟩, v3M 0 0 (x 2), ?_, ?_⟩
        · rw [mem_closedBall, dist_zero_right, ← sqrt_sq (norm_nonneg _), ← sqrt_one, v3_nsq]
          refine sqrt_le_sqrt ?_
          simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, ← hbe]
          exact (pl0 hrho0 h1 2).trans_eq (one_pow 2)
        · simp only [v3M, v3_app, cons_val, le_refl]
        · rw [mem_closedBall, dist_zero_right, ← sqrt_sq (norm_nonneg _), ← sqrt_sq hr, v3_nsq]
          refine sqrt_le_sqrt ?_
          simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val]; linarith
        · ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            add_apply, v3M, v3_app,
            cons_val_zero, cons_val_one, cons_val, add_zero, zero_add]
      · have h1lt : 1 < rho := lt_of_not_ge h1
        have hrp : 0 < rho := by linarith
        refine ⟨v3M (x 0 / rho) (x 1 / rho) 0, ⟨?_, ?_⟩,
          v3M ((1 - 1 / rho) * x 0) ((1 - 1 / rho) * x 1) (x 2), ?_, ?_⟩
        · rw [mem_closedBall, dist_zero_right, ← sqrt_sq (norm_nonneg _), ← sqrt_one, v3_nsq]
          refine sqrt_le_sqrt ?_
          simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val]
          have : (x 0 / rho) ^ 2 + (x 1 / rho) ^ 2 = 1 := by
            rw [div_pow, div_pow, ← add_div, ← hbe, div_self (pnz 2 hrp.ne')]
          linarith
        · simp only [v3M, v3_app, cons_val, le_refl]
        · rw [mem_closedBall, dist_zero_right, ← sqrt_sq (norm_nonneg _), ← sqrt_sq hr, v3_nsq]
          refine sqrt_le_sqrt ?_
          simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val]
          have hgR : ((1 - 1 / rho) * x 0) ^ 2 + ((1 - 1 / rho) * x 1) ^ 2 = (rho - 1) ^ 2 := by
            calc ((1 - 1 / rho) * x 0) ^ 2 + ((1 - 1 / rho) * x 1) ^ 2
                = (1 - 1 / rho) ^ 2 * rho ^ 2 := by rw [hbe]; ring
              _ = ((1 - 1 / rho) * rho) ^ 2 := by ring
              _ = (rho - 1) ^ 2 := by rw [sub_mul, one_mul, one_div_mul_cancel hrp.ne']
          have hhz : (rho - 1) ^ 2 ≤ r ^ 2 - x 2 ^ 2 := by
            calc (rho - 1) ^ 2 ≤ (sqrt (r ^ 2 - x 2 ^ 2)) ^ 2 :=
                  pl0 (by linarith) (by linarith) 2
              _ = r ^ 2 - x 2 ^ 2 := sq_sqrt hr2
          linarith
        · have h1r (z : ℝ) : z / rho + (1 - 1 / rho) * z = z := by
            simp only [div_eq_mul_inv, one_mul]; ring
          ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
            simp only [add_apply, v3M, v3_app, isValue, cons_val_zero, cons_val_one,
              cons_val, zero_add, h1r]
private lemma hSl {r : ℝ} (hr : 0 ≤ r) (f : Vec3 → ℝ) (hf : Continuous f) :
    (∫ x in paintBody unitHemisphere r, f x) = (∫ z in (0 : ℝ)..(1 + r),
        ∫ xy in dk2 (sqrt ((1 + r) ^ 2 - z ^ 2)), f (v3M xy.1 xy.2 z)) +
      (∫ s in (0 : ℝ)..r, ∫ xy in dk2 (1 + sqrt (r ^ 2 - s ^ 2)), f (v3M xy.1 xy.2 (-s))) := by
  let G := paintBody unitHemisphere r; have hGcpt : IsCompact G := by
    dsimp only [G]; rw [pBm hemi_pr.2.1.isClosed hr]
    exact cMk hemi_pr.2.1 (kCB 0 r)
  have hGm : MeasurableSet G := hGcpt.isClosed.measurableSet
  have hint : Integrable (indicator G f) :=
    (hf.continuousOn.integrableOn_compact hGcpt).integrable_indicator hGm
  rw [← iiR hGm, int_vec _ hint]
  let slice : ℝ → ℝ := fun z => if z ∈ Icc (-r) (1 + r) then
      ∫ xy in dk2 (hRad r z), f (v3M xy.1 xy.2 z)
    else 0
  have hfn : (fun z : ℝ => ∫ xy : ℝ × ℝ, indicator G f (v3M xy.1 xy.2 z)) = slice := by
    funext z; dsimp only [slice]
    have hmem : ∀ xy : ℝ × ℝ, v3M xy.1 xy.2 z ∈ G ↔
        z ∈ Icc (-r) (1 + r) ∧ xy ∈ dk2 (hRad r z) := fun ⟨u, v⟩ => by
      rw [pB_hemi_mem hr]
      simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val, mem_Icc, and_assoc]
    by_cases hz : z ∈ Icc (-r) (1 + r)
    · rw [if_pos hz, ← iiR (meas_d2 _)]; congr 1; funext xy
      by_cases hxy : xy ∈ dk2 (hRad r z)
      · rw [indicator_of_mem ((hmem xy).mpr ⟨hz, hxy⟩), indicator_of_mem hxy]
      · rw [indicator_of_notMem (fun h => hxy ((hmem xy).mp h).2), indicator_of_notMem hxy]
    · rw [if_neg hz]
      have h0 : (fun xy : ℝ × ℝ => indicator G f (v3M xy.1 xy.2 z)) = fun _ => 0 :=
        funext fun xy => indicator_of_notMem (fun h => hz ((hmem xy).mp h).1) f
      rw [h0, izR]
  rw [hfn]; let gfn : ℝ → ℝ := fun z => ∫ xy in dk2 (hRad r z), f (v3M xy.1 xy.2 z)
  have haY : slice = indicator (Icc (-r) (1 + r)) gfn := funext fun z => by
    dsimp only [slice, indicator]; split_ifs <;> rfl
  have hfY : Integrable slice := by
    rw [← hfn]; have hmp := mp_cyl.symm
    have hi2 : Integrable (fun p : (ℝ × ℝ) × ℝ => indicator G f (v3Cyl.symm p))
        (volume.prod volume) :=
      (hmp.integrable_comp_emb v3Cyl.symm.measurableEmbedding).mpr hint
    simpa only [vec_sym] using hi2.integral_prod_right
  have hcC : IntegrableOn gfn (Icc (-r) (1 + r)) :=
    (integrable_indicator_iff measurableSet_Icc).mp (haY ▸ hfY)
  rw [haY, iiR measurableSet_Icc, integral_Icc_eq_integral_Ioc]
  have hsp : Ioc (-r) (1 + r) = Ioc (-r) 0 ∪ Ioc 0 (1 + r) :=
    (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
  have hdisj : Disjoint (Ioc (-r) (0 : ℝ)) (Ioc 0 (1 + r)) :=
    disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
  rw [hsp, setIntegral_union hdisj measurableSet_Ioc
    (hcC.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith))))
    (hcC.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith)))),
    ← integral_of_le (show -r ≤ (0 : ℝ) by linarith),
    ← integral_of_le (show (0 : ℝ) ≤ 1 + r by linarith), add_comm]
  congr 1
  · refine intervalIntegral.integral_congr_ae (of_forall fun z hz => ?_)
    rw [uIoc_of_le (by linarith)] at hz
    dsimp only [gfn, hRad]; rw [if_pos hz.1.le]
  · have hneg : (∫ x in (0 : ℝ)..r, gfn (-x)) = ∫ x in -r..(0 : ℝ), gfn x := by
      simpa only [neg_zero] using intervalIntegral.integral_comp_neg gfn (a := (0 : ℝ)) (b := r)
    rw [← hneg]; refine intervalIntegral.integral_congr_ae (of_forall fun s hs => ?_)
    rw [uIoc_of_le hr] at hs
    have hsn : ¬ (0 : ℝ) ≤ -s := by linarith [hs.1]
    dsimp only [gfn, hRad]; rw [if_neg hsn, neg_sq]
private lemma ivl_pow (a : ℝ) (k : ℕ) :
    (∫ x in (0 : ℝ)..a, x ^ k) = a ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have hftc := integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
    (f' := fun x : ℝ => x ^ k)
    (fun x _ => by
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hd := (hasDerivAt_pow (k + 1) x).div_const ((k + 1 : ℕ) : ℝ)
      rwa [Nat.add_sub_cancel, mul_div_cancel_left₀ _ hne] at hd)
    ((continuous_pow k).intervalIntegrable 0 a)
  rw [hftc, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero]
private lemma hVp {r : ℝ} (hr : 0 ≤ r) : 0 < hemiVolPoly r := by
  dsimp only [hemiVolPoly]; positivity
private lemma hMm {r : ℝ} (hr : 0 ≤ r) :
    volume.real (paintBody unitHemisphere r) = pi * hemiVolPoly r ∧
    (∫ x in paintBody unitHemisphere r, x) = (pi * hemiMomPoly r) • single 2 (1 : ℝ) ∧
    setCentroid (paintBody unitHemisphere r) = (hemiMomPoly r / hemiVolPoly r) • single 2 (1 : ℝ) ∧
    (∀ rho0 : ℝ, 0 < rho0 →
      let rho := indicator (paintBody unitHemisphere r) (fun _ => rho0)
      totalMass rho = rho0 * pi * hemiVolPoly r ∧
      centerOfMass rho = (hemiMomPoly r / hemiVolPoly r) • single 2 (1 : ℝ) ∧
      centralQuadrupole rho =
        diagonal ![-hemiQuadParam r, -hemiQuadParam r, 2 * hemiQuadParam r]) := by
  let G := paintBody unitHemisphere r; let A : ℝ := 1 + r
  have hA : 0 ≤ A := by dsimp only [A]; linarith
  have snn {a b : ℝ} (h : a ∈ Icc 0 b) : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (pl0 h.1 h.2 2)
  obtain ⟨hi0, hi1, hi2⟩ := semi_tr hr
  have hci : ∀ k : ℕ, IntervalIntegrable (fun x : ℝ => x ^ k) volume 0 A :=
    fun k => (continuous_pow k).intervalIntegrable 0 A
  have hcir : ∀ k : ℕ, IntervalIntegrable (fun x : ℝ => x ^ k) volume 0 r :=
    fun k => (continuous_pow k).intervalIntegrable 0 r
  have hcu : ∀ k : ℕ, IntervalIntegrable (fun s : ℝ => s ^ k * sqrt (r ^ 2 - s ^ 2))
        volume 0 r := fun k =>
    ((continuous_pow k).mul ((continuous_const.sub (continuous_pow 2)).sqrt)).intervalIntegrable 0 r
  have hcu0 : IntervalIntegrable (fun s : ℝ => sqrt (r ^ 2 - s ^ 2))
      volume 0 r := by simpa only [pow_zero, one_mul] using hcu 0
  have hcu1 : IntervalIntegrable (fun s : ℝ => s * sqrt (r ^ 2 - s ^ 2))
      volume 0 r := by simpa only [pow_one] using hcu 1
  have hvol : volume.real G = pi * hemiVolPoly r := by
    have h1 : volume.real G = ∫ _ in G, (1 : ℝ) := by rw [scR, mul_one]
    rw [h1, hSl hr _ continuous_const]
    have hup : (∫ z in (0 : ℝ)..A, ∫ _ in dk2 (sqrt (A ^ 2 - z ^ 2)), (1 : ℝ)) =
        pi * (2 / 3 * A ^ 3) := by
      have hc : (∫ z in (0 : ℝ)..A, ∫ _ in dk2 (sqrt (A ^ 2 - z ^ 2)), (1 : ℝ)) =
          ∫ z in (0 : ℝ)..A, pi * (A ^ 2 - z ^ 2) :=
        ivcg fun z hz => by
          rw [uIcc_of_le hA] at hz; rw [(d2_int (sqrt_nonneg _)).1, sq_sqrt (snn hz)]
      rw [hc, ivm, ivS intervalIntegrable_const (hci 2), ivc, ivl_pow A 2]
      norm_num; ring
    have hlo : (∫ s in (0 : ℝ)..r, ∫ _ in dk2 (1 + sqrt (r ^ 2 - s ^ 2)), (1 : ℝ)) =
        pi * (r + pi / 2 * r ^ 2 + 2 / 3 * r ^ 3) := by
      have hc : (∫ s in (0 : ℝ)..r, ∫ _ in dk2 (1 + sqrt (r ^ 2 - s ^ 2)), (1 : ℝ)) =
          ∫ s in (0 : ℝ)..r, pi * ((1 + r ^ 2) - s ^ 2 + 2 * sqrt (r ^ 2 - s ^ 2)) :=
        ivcg fun s hs => by
          rw [uIcc_of_le hr] at hs; rw [(d2_int (by positivity)).1]
          set u : ℝ := sqrt (r ^ 2 - s ^ 2)
          have hus : u ^ 2 = r ^ 2 - s ^ 2 := sq_sqrt (snn hs)
          calc pi * (1 + u) ^ 2 = pi * (1 + u ^ 2 + 2 * u) := by ring
            _ = pi * (1 + r ^ 2 - s ^ 2 + 2 * u) := by rw [hus]; ring
      rw [hc, ivm, ivA (intervalIntegrable_const.sub (hcir 2)) (ivCM hcu0 2),
        ivS intervalIntegrable_const (hcir 2),
        ivm, ivc,
        ivl_pow r 2, hi0]
      norm_num; ring
    change (∫ z in (0 : ℝ)..A, _) + _ = _; rw [hup, hlo]; dsimp only [A, hemiVolPoly]; ring
  have hGcpt : IsCompact G := by
    dsimp only [G]; rw [pBm hemi_pr.2.1.isClosed hr]
    exact cMk hemi_pr.2.1 (kCB 0 r)
  have hGm : MeasurableSet G := hGcpt.isClosed.measurableSet
  have hbc : IntegrableOn (fun x : Vec3 => x) G := continuousOn_id.integrableOn_compact hGcpt
  have hcoord : ∀ i : Fin 3, (∫ x in G, x) i = ∫ x in G, x i := fun i => by
    let ei : Vec3 := single i 1
    have hpt : ∀ w : Vec3, inner ℝ ei w = w i := fun w => by
      rw [v3_inn]; fin_cases i <;> simp [ei, single]
    rw [← hpt]; simpa only [innerSL_apply_apply, hpt] using
      (ContinuousLinearMap.integral_comp_comm (innerSL ℝ ei) hbc).symm
  have hx0 : (∫ x in G, x 0) = 0 := by
    rw [hSl hr _ (cAp 0)]
    have hu : (∫ z in (0 : ℝ)..A, ∫ xy in dk2 (sqrt (A ^ 2 - z ^ 2)), (v3M xy.1 xy.2 z) 0) = 0 := by
      exact (ivcg fun z _ =>
        (d2_int (sqrt_nonneg _)).2.2.1).trans ivz
    have hl : (∫ s in (0 : ℝ)..r,
        ∫ xy in dk2 (1 + sqrt (r ^ 2 - s ^ 2)), (v3M xy.1 xy.2 (-s)) 0) = 0 := by
      refine (ivcg fun s _ => ?_).trans ivz
      exact (d2_int (by positivity)).2.2.1
    change (∫ z in (0 : ℝ)..A, _) + _ = 0; rw [hu, hl, add_zero]
  have hx1 : (∫ x in G, x 1) = 0 := by
    rw [hSl hr _ (cAp 1)]
    have hu : (∫ z in (0 : ℝ)..A, ∫ xy in dk2 (sqrt (A ^ 2 - z ^ 2)), (v3M xy.1 xy.2 z) 1) = 0 := by
      refine (ivcg fun z _ => ?_).trans ivz
      exact (d2_int (sqrt_nonneg _)).2.2.2.1
    have hl : (∫ s in (0 : ℝ)..r,
        ∫ xy in dk2 (1 + sqrt (r ^ 2 - s ^ 2)), (v3M xy.1 xy.2 (-s)) 1) = 0 := by
      refine (ivcg fun s _ => ?_).trans ivz
      exact (d2_int (by positivity)).2.2.2.1
    change (∫ z in (0 : ℝ)..A, _) + _ = 0; rw [hu, hl, add_zero]
  have hx2 : (∫ x in G, x 2) = pi * hemiMomPoly r := by
    rw [hSl hr _ (cAp 2)]
    have hu : (∫ z in (0 : ℝ)..A, ∫ xy in dk2 (sqrt (A ^ 2 - z ^ 2)), (v3M xy.1 xy.2 z) 2) =
        pi * (1 / 4 * A ^ 4) := by
      have hc : (∫ z in (0 : ℝ)..A, ∫ xy in dk2 (sqrt (A ^ 2 - z ^ 2)), (v3M xy.1 xy.2 z) 2) =
          ∫ z in (0 : ℝ)..A, pi * (A ^ 2 * z - z ^ 3) :=
        ivcg fun z hz => by
          rw [uIcc_of_le hA] at hz
          have hvD : volume.real (dk2 (sqrt (A ^ 2 - z ^ 2))) = pi * (A ^ 2 - z ^ 2) := by
            have h1 := (d2_int (sqrt_nonneg (A ^ 2 - z ^ 2))).1
            rwa [scR, mul_one, sq_sqrt (snn hz)] at h1
          simp only [v3M, v3_app, cons_val, scR, hvD]; ring
      have hci1 : IntervalIntegrable (fun x : ℝ => x) volume 0 A := by
        simpa only [pow_one] using hci 1
      have hiv1 : (∫ x in (0 : ℝ)..A, x) = A ^ 2 / 2 := by
        have h := ivl_pow A 1; simp only [pow_one, Nat.reduceAdd, Nat.cast_ofNat] at h; exact h
      rw [hc, ivm, ivS (ivCM hci1 (A ^ 2)) (hci 3), ivm, hiv1, ivl_pow A 3]
      norm_num; ring
    have hl : (∫ s in (0 : ℝ)..r, ∫ xy in dk2 (1 + sqrt (r ^ 2 - s ^ 2)), (v3M xy.1 xy.2 (-s)) 2) =
        -(pi * (1 / 2 * r ^ 2 + 2 / 3 * r ^ 3 + 1 / 4 * r ^ 4)) := by
      have hc : (∫ s in (0 : ℝ)..r,
          ∫ xy in dk2 (1 + sqrt (r ^ 2 - s ^ 2)), (v3M xy.1 xy.2 (-s)) 2) =
          ∫ s in (0 : ℝ)..r,
            (-pi) * ((1 + r ^ 2) * s ^ 1 - s ^ 3 + 2 * (s * sqrt (r ^ 2 - s ^ 2))) :=
        ivcg fun s hs => by
          rw [uIcc_of_le hr] at hs; set u : ℝ := sqrt (r ^ 2 - s ^ 2)
          have hus : u ^ 2 = r ^ 2 - s ^ 2 := sq_sqrt (snn hs)
          have hvD : volume.real (dk2 (1 + u)) = pi * (1 + u) ^ 2 := by
            have h1 := (d2_int (show 0 ≤ 1 + u by positivity)).1
            rwa [scR, mul_one] at h1
          simp only [v3M, v3_app, cons_val, scR, hvD, pow_one]
          calc (pi * (1 + u) ^ 2) * (-s) = -pi * (s + s * u ^ 2 + 2 * (s * u)) := by ring
            _ = -pi * ((1 + r ^ 2) * s - s ^ 3 + 2 * (s * u)) := by rw [hus]; ring
      rw [hc, ivm, ivA ((ivCM (hcir 1) _).sub (hcir 3)) (ivCM hcu1 2),
        ivS (ivCM (hcir 1) _) (hcir 3),
        ivm, ivm,
        ivl_pow r 1, ivl_pow r 3, hi1]
      norm_num; ring
    change (∫ z in (0 : ℝ)..A, _) + _ = _; rw [hu, hl]; dsimp only [A, hemiMomPoly]; ring
  have hmom : (∫ x in G, x) = (pi * hemiMomPoly r) • single 2 (1 : ℝ) := by
    ext i; rw [hcoord i]; fin_cases i <;> simp [single, hx0, hx1, hx2]
  have hVne : hemiVolPoly r ≠ 0 := ne_of_gt (hVp hr)
  have hcent : setCentroid G = (hemiMomPoly r / hemiVolPoly r) • single 2 (1 : ℝ) := by
    simp only [setCentroid, hvol, hmom, smul_smul, div_eq_mul_inv, mul_inv]; congr 1
    trans (pi * pi⁻¹) * (hemiMomPoly r * (hemiVolPoly r)⁻¹)
    · ring
    · rw [mc0 pi_ne_zero, one_mul]
  have hqzz : (∫ x in G, (3 * x 2 * x 2 - ‖x‖ ^ 2)) = -(2 * pi *
        (r / 4 + pi / 4 * r ^ 2 + 2 / 3 * r ^ 3 + pi / 16 * r ^ 4)) := by
    have hcf : Continuous (fun x : Vec3 => 3 * x 2 * x 2 - ‖x‖ ^ 2) :=
      ((continuous_const.mul (cAp 2)).mul
        (cAp 2)).sub (continuous_norm.pow 2)
    rw [hSl hr _ hcf]
    have hslZ : ∀ (R z : ℝ), 0 ≤ R →
        (∫ xy in dk2 R, (3 * (v3M xy.1 xy.2 z) 2 * (v3M xy.1 xy.2 z) 2 -
          ‖v3M xy.1 xy.2 z‖ ^ 2)) = pi * (2 * z ^ 2 * R ^ 2 - 1 / 2 * R ^ 4) := by
      intro R z hR0
      have heq : (fun xy : ℝ × ℝ => 3 * (v3M xy.1 xy.2 z) 2 * (v3M xy.1 xy.2 z) 2 -
          ‖v3M xy.1 xy.2 z‖ ^ 2) = fun xy : ℝ × ℝ => 2 * z ^ 2 - (xy.1 ^ 2 + xy.2 ^ 2) := by
        funext xy; rw [v3_nsq]
        simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val]; ring
      obtain ⟨hd1, hdr2, _⟩ := d2_int hR0; have hcD := cpt_d2 hR0
      have hfc : IntegrableOn (fun _ : ℝ × ℝ => 2 * z ^ 2) (dk2 R) :=
        continuousOn_const.integrableOn_compact hcD
      have hfr : IntegrableOn (fun xy : ℝ × ℝ => xy.1 ^ 2 + xy.2 ^ 2) (dk2 R) :=
        ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn.integrableOn_compact hcD
      have hvD : volume.real (dk2 R) = pi * R ^ 2 := by rwa [scR, mul_one] at hd1
      rw [heq, isubR hfc hfr, scR, hvD, hdr2]; ring
    have hu : (∫ z in (0 : ℝ)..A, ∫ xy in dk2 (sqrt (A ^ 2 - z ^ 2)),
          (3 * (v3M xy.1 xy.2 z) 2 * (v3M xy.1 xy.2 z) 2 - ‖v3M xy.1 xy.2 z‖ ^ 2)) =
        0 := by
      have hc : (∫ z in (0 : ℝ)..A, ∫ xy in dk2 (sqrt (A ^ 2 - z ^ 2)),
            (3 * (v3M xy.1 xy.2 z) 2 * (v3M xy.1 xy.2 z) 2 - ‖v3M xy.1 xy.2 z‖ ^ 2)) =
          ∫ z in (0 : ℝ)..A, pi * ((-1 / 2 * A ^ 4) + 3 * A ^ 2 * z ^ 2 - 5 / 2 * z ^ 4) :=
        ivcg fun z hz => by
          rw [uIcc_of_le hA] at hz; rw [hslZ _ _ (sqrt_nonneg _)]
          have hs := sq_sqrt (snn hz)
          have hs4 : sqrt (A ^ 2 - z ^ 2) ^ 4 = (A ^ 2 - z ^ 2) ^ 2 := by
            calc sqrt (A ^ 2 - z ^ 2) ^ 4 = (sqrt (A ^ 2 - z ^ 2) ^ 2) ^ 2 := by ring
              _ = (A ^ 2 - z ^ 2) ^ 2 := by rw [hs]
          rw [hs, hs4]; ring
      rw [hc, ivm, ivS (intervalIntegrable_const.add (ivCM (hci 2) _)) (ivCM (hci 4) _),
        ivA intervalIntegrable_const (ivCM (hci 2) _),
        ivm (3 * A ^ 2),
        ivm (5 / 2),
        ivc, ivl_pow A 2, ivl_pow A 4]
      norm_num; ring
    have hl : (∫ s in (0 : ℝ)..r, ∫ xy in dk2 (1 + sqrt (r ^ 2 - s ^ 2)),
          (3 * (v3M xy.1 xy.2 (-s)) 2 * (v3M xy.1 xy.2 (-s)) 2 - ‖v3M xy.1 xy.2 (-s)‖ ^ 2)) =
        -(2 * pi * (r / 4 + pi / 4 * r ^ 2 + 2 / 3 * r ^ 3 + pi / 16 * r ^ 4)) := by
      have hc : (∫ s in (0 : ℝ)..r, ∫ xy in dk2 (1 + sqrt (r ^ 2 - s ^ 2)),
            (3 * (v3M xy.1 xy.2 (-s)) 2 * (v3M xy.1 xy.2 (-s)) 2 - ‖v3M xy.1 xy.2 (-s)‖ ^ 2)) =
          ∫ s in (0 : ℝ)..r, pi *
            (((-1 / 2 - 3 * r ^ 2 - 1 / 2 * r ^ 4) + (5 + 3 * r ^ 2) * s ^ 2 - 5 / 2 * s ^ 4) +
              ((-2 - 2 * r ^ 2) * sqrt (r ^ 2 - s ^ 2) + 6 * (s ^ 2 * sqrt (r ^ 2 - s ^ 2)))) :=
        ivcg fun s hs => by
          rw [uIcc_of_le hr] at hs; rw [hslZ _ _ (by positivity)]
          set u : ℝ := sqrt (r ^ 2 - s ^ 2)
          have hu2 : u ^ 2 = r ^ 2 - s ^ 2 := sq_sqrt (snn hs)
          have h1 : 2 * (-s) ^ 2 * (1 + u) ^ 2 - 1 / 2 * (1 + u) ^ 4 =
              2 * s ^ 2 * (1 + 2 * u + u ^ 2) -
                1 / 2 * (1 + 4 * u + 6 * u ^ 2 + 4 * u ^ 2 * u + (u ^ 2) ^ 2) := by ring
          rw [h1, hu2]; ring
      rw [hc, ivm, ivA ((intervalIntegrable_const.add (ivCM (hcir 2) _)).sub (ivCM (hcir 4) _))
          ((ivCM hcu0 _).add (ivCM (hcu 2) _)), ivS
          (intervalIntegrable_const.add (ivCM (hcir 2) _)) (ivCM (hcir 4) _),
        ivA intervalIntegrable_const (ivCM (hcir 2) _),
        ivA (ivCM hcu0 _) (ivCM (hcu 2) _),
        ivm, ivm,
        ivm, ivm,
        ivc, ivl_pow r 2, ivl_pow r 4, hi0, hi2]
      norm_num; ring
    change (∫ z in (0 : ℝ)..A, _) + _ = _; rw [hu, hl, zero_add]
  have hbV : ∀ i : Fin 3, i ≠ 2 → (∫ x in G, (3 * x i * x i - ‖x‖ ^ 2)) =
      -(1 / 2 : ℝ) * ∫ x in G, (3 * x 2 * x 2 - ‖x‖ ^ 2) := fun i hi => by
    have hhn : Continuous (fun x : Vec3 => 3 * x i * x i - ‖x‖ ^ 2) :=
      ((continuous_const.mul (cAp i)).mul
        (cAp i)).sub (continuous_norm.pow 2)
    have hhw : Continuous (fun x : Vec3 => 3 * x 2 * x 2 - ‖x‖ ^ 2) :=
      ((continuous_const.mul (cAp 2)).mul
        (cAp 2)).sub (continuous_norm.pow 2)
    have hsl : ∀ (R z : ℝ), 0 ≤ R → (∫ xy in dk2 R, (3 * (v3M xy.1 xy.2 z) i * (v3M xy.1 xy.2 z) i -
          ‖v3M xy.1 xy.2 z‖ ^ 2)) =
        -(1 / 2 : ℝ) * ∫ xy in dk2 R, (3 * (v3M xy.1 xy.2 z) 2 * (v3M xy.1 xy.2 z) 2 -
          ‖v3M xy.1 xy.2 z‖ ^ 2) := fun R z hR0 => by
      obtain ⟨hd1, hdr2, _, _, _, hdx2, hdy2⟩ := d2_int hR0; have hcD := cpt_d2 hR0
      have hR' : (fun xy : ℝ × ℝ => 3 * (v3M xy.1 xy.2 z) 2 * (v3M xy.1 xy.2 z) 2 -
          ‖v3M xy.1 xy.2 z‖ ^ 2) =
          fun xy : ℝ × ℝ => 2 * z ^ 2 * 1 - (xy.1 ^ 2 + xy.2 ^ 2) := by
        funext xy; rw [v3_nsq]
        simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val]; ring
      have hfc1 : IntegrableOn (fun _ : ℝ × ℝ => 2 * z ^ 2 * 1) (dk2 R) :=
        continuousOn_const.integrableOn_compact hcD
      have hfr : IntegrableOn (fun xy : ℝ × ℝ => xy.1 ^ 2 + xy.2 ^ 2) (dk2 R) :=
        ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn.integrableOn_compact hcD
      rw [hR', isubR hfc1 hfr, icm (2 * z ^ 2), hd1, hdr2]
      have hfu : IntegrableOn (fun xy : ℝ × ℝ => xy.1 ^ 2) (dk2 R) :=
        (continuous_fst.pow 2).continuousOn.integrableOn_compact hcD
      have hfv : IntegrableOn (fun xy : ℝ × ℝ => xy.2 ^ 2) (dk2 R) :=
        (continuous_snd.pow 2).continuousOn.integrableOn_compact hcD
      have hfc : IntegrableOn (fun _ : ℝ × ℝ => z ^ 2 * 1) (dk2 R) :=
        continuousOn_const.integrableOn_compact hcD
      fin_cases i
      · have hL : (fun xy : ℝ × ℝ => 3 * (v3M xy.1 xy.2 z) 0 * (v3M xy.1 xy.2 z) 0 -
            ‖v3M xy.1 xy.2 z‖ ^ 2) =
            fun xy : ℝ × ℝ => (2 * xy.1 ^ 2 - xy.2 ^ 2) - z ^ 2 * 1 := by
          funext xy; rw [v3_nsq]; simp only [v3M, v3_app, cons_val_zero,
            cons_val_one, cons_val]; ring
        dsimp only [Fin.zero_eta]; rw [hL, isubR (subI (cmI hfu 2) hfv) hfc,
          isubR (cmI hfu 2) hfv, icm (2 : ℝ), icm (z ^ 2),
          hdx2, hdy2, hd1]; ring
      · have hL : (fun xy : ℝ × ℝ => 3 * (v3M xy.1 xy.2 z) 1 * (v3M xy.1 xy.2 z) 1 -
            ‖v3M xy.1 xy.2 z‖ ^ 2) =
            fun xy : ℝ × ℝ => (2 * xy.2 ^ 2 - xy.1 ^ 2) - z ^ 2 * 1 := by
          funext xy; rw [v3_nsq]; simp only [v3M, v3_app, cons_val_zero,
            cons_val_one, cons_val]; ring
        dsimp only [Fin.mk_one]; rw [hL, isubR (subI (cmI hfv 2) hfu) hfc,
          isubR (cmI hfv 2) hfu, icm (2 : ℝ), icm (z ^ 2),
          hdx2, hdy2, hd1]; ring
      · exact absurd rfl hi
    rw [hSl hr _ hhn, hSl hr _ hhw, mul_add, ← ivm, ← ivm]
    exact congr_arg₂ (· + ·) (ivcg fun _ _ => hsl _ _ (sqrt_nonneg _))
      (ivcg fun _ _ => hsl _ _ (by positivity))
  have hbl := hbV 0 (by omega)
  have hfe : (∫ x in G, (3 * x 1 * x 1 - ‖x‖ ^ 2)) = ∫ x in G, (3 * x 0 * x 0 - ‖x‖ ^ 2) :=
    (hbV 1 (by omega)).trans hbl.symm
  have hqoff : ∀ i j : Fin 3, i ≠ j → (∫ x in G, (3 * x i * x j)) = 0 := fun i j hij => by
    have hcij : Continuous (fun x : Vec3 => 3 * x i * x j) :=
      (continuous_const.mul (cAp i)).mul (cAp j)
    rw [hSl hr _ hcij]
    have hsl : ∀ (R z : ℝ), 0 ≤ R →
        (∫ xy in dk2 R, 3 * (v3M xy.1 xy.2 z) i * (v3M xy.1 xy.2 z) j) = 0 := by
      intro R z hR0; obtain ⟨_, _, hdx, hdy, hdxy, _⟩ := d2_int hR0
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact absurd rfl hij
      · dsimp only [isValue, v3M]; simp_rw [v3_app, cons_val_one, cons_val_zero,
          mul_assoc, icm, hdxy, mul_zero]
      · dsimp only [isValue, v3M]; simp_rw [v3_app, cons_val_zero, cons_val,
          show ∀ u : ℝ, 3 * u * z = (3 * z) * u from fun u => by ring, icm, hdx, mul_zero]
      · dsimp only [isValue, v3M]; simp_rw [v3_app, cons_val_one, cons_val_zero,
          show ∀ u v : ℝ, 3 * v * u = 3 * (u * v) from fun u v => by ring, icm, hdxy, mul_zero]
      · exact absurd rfl hij
      · dsimp only [isValue, v3M]; simp_rw [v3_app, cons_val_one, cons_val,
          show ∀ v : ℝ, 3 * v * z = (3 * z) * v from fun v => by ring, icm, hdy, mul_zero]
      · dsimp only [isValue, v3M]
        simp_rw [v3_app, cons_val_zero, cons_val, mul_assoc, icm, hdx, mul_zero]
      · dsimp only [isValue, v3M]
        simp_rw [v3_app, cons_val_one, cons_val, mul_assoc, icm, hdy, mul_zero]
      · exact absurd rfl hij
    rw [(ivcg fun z _ => hsl _ _ (sqrt_nonneg _)).trans
        ivz,
      (ivcg fun s _ => hsl _ _ (by positivity)).trans
        ivz, add_zero]
  refine ⟨hvol, hmom, hcent, fun rho0 hrho0 => ?_⟩
  let rho := indicator G (fun _ => rho0)
  have htm : totalMass rho = rho0 * pi * hemiVolPoly r := by
    simp only [totalMass, rho, iiR hGm, scR, hvol]; ring
  have hcm : centerOfMass rho = (hemiMomPoly r / hemiVolPoly r) • single 2 (1 : ℝ) := by
    have hind : (fun x : Vec3 => rho x • x) = indicator G (fun x => rho0 • x) := funext fun x => by
        by_cases hx : x ∈ G <;>
          simp only [rho, indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true, zero_smul]
    rw [centerOfMass, hind, iiV hGm, isV, htm, hmom, smul_smul, smul_smul]
    congr 1; simp only [div_eq_mul_inv, mul_inv]
    trans (rho0 * rho0⁻¹) * (pi * pi⁻¹) * (hemiMomPoly r * (hemiVolPoly r)⁻¹)
    · ring
    · rw [mc0 hrho0.ne', mc0 pi_ne_zero, one_mul, one_mul]
  have hdD : Integrable rho :=
    (continuousOn_const.integrableOn_compact hGcpt).integrable_indicator hGm
  have hfd : ∀ x, 0 ≤ rho x := fun x => indicator_nonneg (fun _ _ => hrho0.le) x
  obtain ⟨Rbig, hRbig⟩ := hGcpt.isBounded.subset_closedBall (0 : Vec3)
  have hco : ∀ x, max Rbig 1 < ‖x - 0‖ → rho x = 0 := fun x hx =>
    indicator_of_notMem (fun hm => by
      have := hRbig hm; rw [mem_closedBall, dist_zero_right] at this
      rw [sub_zero] at hx; linarith [le_max_left Rbig 1]) _
  have hgb : 0 < totalMass rho := by rw [htm]; exact mul_pos (mul_pos hrho0 pi_pos) (hVp hr)
  have hpa := (qAx hdD hfd hco hgb).1
  have hq0 : ∀ i j : Fin 3, quadrupoleTensor rho 0 i j = (totalMass rho)⁻¹ * (rho0 * ∫ x in G,
        (3 * x i * x j - if i = j then ‖x‖ ^ 2 else 0)) := fun i j => by
    simp only [quadrupoleTensor, sub_zero]; congr 1
    have hind : (fun x : Vec3 => rho x * (3 * x i * x j - if i = j then ‖x‖ ^ 2 else 0)) =
        indicator G (fun x => rho0 * (3 * x i * x j - if i = j then ‖x‖ ^ 2 else 0)) :=
      funext fun x => by
        by_cases hx : x ∈ G <;>
          simp only [rho, indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true, zero_mul]
    rw [hind, iiR hGm, icm]
  have hqc : centralQuadrupole rho =
      diagonal ![-hemiQuadParam r, -hemiQuadParam r, 2 * hemiQuadParam r] := by
    ext i j; have hp := hpa i j; simp only [sub_zero] at hp
    have hhb : centralQuadrupole rho i j = quadrupoleTensor rho 0 i j -
        (3 * centerOfMass rho i * centerOfMass rho j -
          if i = j then ‖centerOfMass rho‖ ^ 2 else 0) := by linarith
    rw [hhb, hq0 i j, hcm]
    have hhk : ‖(hemiMomPoly r / hemiVolPoly r) • (single (2 : Fin 3) (1 : ℝ))‖ ^ 2 =
        (hemiMomPoly r / hemiVolPoly r) ^ 2 := by
      have he2n : ‖(single (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by
        simp only [single, norm_single, norm_eq_abs, abs_one]
      rw [norm_smul, he2n, mul_one, norm_eq_abs, sq_abs]
    have hq0' (a : ℝ) : (rho0 * pi * hemiVolPoly r)⁻¹ * (rho0 * a) = a / (pi * hemiVolPoly r) := by
      simp only [div_eq_mul_inv, mul_inv]
      trans (rho0 * rho0⁻¹) * (a * (pi⁻¹ * (hemiVolPoly r)⁻¹))
      · ring
      · rw [mc0 hrho0.ne', one_mul]
    have hqd : (∫ x in G, (3 * x 2 * x 2 - ‖x‖ ^ 2)) / (pi * hemiVolPoly r) =
        2 * (hemiQuadParam r + (hemiMomPoly r / hemiVolPoly r) ^ 2) := by
      rw [hqzz, div_eq_iff (mul_ne_zero pi_ne_zero hVne)]; dsimp only [hemiQuadParam]
      rw [neg_div, sub_add_cancel,
        show 2 * -((r / 4 + pi / 4 * r ^ 2 + 2 / 3 * r ^ 3 + pi / 16 * r ^ 4) / hemiVolPoly r) *
          (pi * hemiVolPoly r) = -(2 * pi * ((r / 4 + pi / 4 * r ^ 2 + 2 / 3 * r ^ 3 +
            pi / 16 * r ^ 4) / hemiVolPoly r * hemiVolPoly r)) by ring,
        div_mul_cancel₀ _ hVne]
    rw [hhk, htm, hq0']
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, diagonal_apply_eq, PiLp.smul_apply, single, single_apply,
        smul_eq_mul]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · simp only [isValue, reduceEq, ↓reduceIte, cons_val_zero]; rw [hbl, mul_div_assoc, hqd]; ring
      · simp only [isValue, reduceEq, ↓reduceIte, cons_val_one, cons_val_zero]
        rw [hfe, hbl, mul_div_assoc, hqd]; ring
      · simp only [isValue, ↓reduceIte, cons_val]; rw [hqd]; ring
    · have hs {k : Fin 3} (hk : k ≠ 2) :
          ((hemiMomPoly r / hemiVolPoly r) • (single 2 (1 : ℝ) : Vec3)) k = 0 := by
        rw [PiLp.smul_apply, single, PiLp.single_apply, if_neg hk, smul_zero]
      have h0 : 3 * ((hemiMomPoly r / hemiVolPoly r) • (single 2 (1 : ℝ) : Vec3)) i *
          ((hemiMomPoly r / hemiVolPoly r) • (single 2 (1 : ℝ) : Vec3)) j = 0 := by
        rcases (show i ≠ 2 ∨ j ≠ 2 by omega) with h | h
        · rw [hs h, mul_zero, zero_mul]
        · rw [hs h, mul_zero]
      simp only [hij, ↓reduceIte, sub_zero, diagonal_apply_ne _ hij, hqoff i j hij, zero_div, h0]
  exact ⟨htm, hcm, hqc⟩
private lemma sup_hemi {u : Vec3} (hu : ‖u‖ = 1) :
    supportFun unitHemisphere u = if 0 ≤ u 2 then 1 else sqrt (1 - u 2 ^ 2) := by
  have husq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by rw [← v3_nsq, hu, one_pow]
  have hne : ((fun x : Vec3 => inner ℝ x u) '' unitHemisphere).Nonempty :=
    ⟨0, 0, hemi_pr.2.2.2.1, inner_zero_left u⟩
  have hbdd : BddAbove ((fun x : Vec3 => inner ℝ x u) '' unitHemisphere) :=
    (hemi_pr.2.1.image (continuous_id.inner continuous_const)).bddAbove
  dsimp only [supportFun]
  split_ifs with hu2
  · refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ?_)
    · rintro _ ⟨x, ⟨hxB, _⟩, rfl⟩; rw [mem_closedBall, dist_zero_right] at hxB
      exact (real_inner_le_norm x u).trans (by rw [hu, mul_one]; exact hxB)
    · refine ⟨u, ⟨by simp only [mem_closedBall, dist_zero_right, hu, le_refl], hu2⟩, ?_⟩
      dsimp only; rw [isn, hu, one_pow]
  · have hu2n : u 2 < 0 := lt_of_not_ge hu2; let s : ℝ := sqrt (1 - u 2 ^ 2)
    have hs0 : 0 ≤ s := sqrt_nonneg _
    have hbJ : u 0 ^ 2 + u 1 ^ 2 = s ^ 2 := by
      dsimp only [s]; rw [sq_sqrt (by linarith [s0n (u 0), s0n (u 1)])]; linarith
    refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ?_)
    · rintro _ ⟨x, ⟨hxB, hx2⟩, rfl⟩; rw [mem_closedBall, dist_zero_right] at hxB
      have hxsq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
        have := (pl0 (norm_nonneg x) hxB 2).trans_eq (one_pow 2)
        linarith [v3_nsq x, s0n (x 2)]
      dsimp only; rw [v3_inn]
      have hxy : x 0 * u 0 + x 1 * u 1 ≤ s := by
        by_cases hn : x 0 * u 0 + x 1 * u 1 ≤ 0
        · exact hn.trans hs0
        · have hnn' : 0 ≤ x 0 * u 0 + x 1 * u 1 := le_of_not_ge hn
          rw [← sqrt_sq hnn', ← sqrt_sq hs0]; refine sqrt_le_sqrt ?_
          have h1 : (x 0 * u 0 + x 1 * u 1) ^ 2 ≤ (x 0 ^ 2 + x 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by
            linarith [s0n (x 0 * u 1 - x 1 * u 0)]
          rw [hbJ] at h1
          exact h1.trans ((mlr hxsq (s0n s)).trans_eq (one_mul _))
      linarith [mul_nonpos_of_nonneg_of_nonpos hx2 hu2n.le]
    · by_cases hs_z : s = 0
      · exact ⟨0, hemi_pr.2.2.2.1,
          by dsimp only; rw [inner_zero_left]; exact hs_z.symm⟩
      · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_z)
        refine ⟨v3M (u 0 / s) (u 1 / s) 0, ⟨?_, ?_⟩, ?_⟩
        · rw [mem_closedBall, dist_zero_right, ← sqrt_sq (norm_nonneg _), ← sqrt_one, v3_nsq]
          refine sqrt_le_sqrt ?_
          simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val]
          have : (u 0 / s) ^ 2 + (u 1 / s) ^ 2 = 1 := by
            rw [div_pow, div_pow, ← add_div, hbJ, div_self (pnz 2 hsp.ne')]
          linarith
        · simp only [v3M, v3_app, cons_val, le_refl]
        · dsimp only; rw [v3_inn]
          simp only [v3M, v3_app, cons_val_zero, cons_val_one, cons_val, zero_mul, add_zero]
          calc u 0 / s * u 0 + u 1 / s * u 1 = (u 0 ^ 2 + u 1 ^ 2) / s := by ring
            _ = s := by rw [hbJ, sq, mul_div_cancel_left₀ s hsp.ne']
private lemma st_hemi [MeasurableSpace SO3] [BorelSpace SO3]
    (mu : Measure SO3) [mu.IsHaarMeasure] [IsProbabilityMeasure mu] :
    steinerPoint unitHemisphere mu = (1 / 4 : ℝ) • single 2 (1 : ℝ) := by
  let e2 : Vec3 := single 2 (1 : ℝ)
  have he2 : ‖e2‖ = 1 := by simp only [e2, single, norm_single, norm_eq_abs, abs_one]
  let phi : ℝ → ℝ := fun t => if 0 ≤ t then 1 else sqrt (1 - max (-1 : ℝ) (min 1 t) ^ 2)
  have hclamp : Continuous (fun t : ℝ => max (-1 : ℝ) (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have haZ : Continuous phi := by
    refine Continuous.if_le continuous_const ((continuous_const.sub (hclamp.pow 2)).sqrt)
      continuous_const continuous_id fun t ht => ?_
    subst ht; norm_num
  have hcV : ∀ g : SO3, supportFun unitHemisphere (rotVec g e2) = phi ((rotVec g e2) 2) := by
    intro g
    have hn : ‖rotVec g e2‖ = 1 := by rw [rNm, he2]
    have habs : |(rotVec g e2) 2| ≤ 1 := by
      have := PiLp.norm_apply_le (rotVec g e2) 2; simpa only [hn, norm_eq_abs] using this
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    rw [sup_hemi hn]; dsimp only [phi]; rw [min_eq_right hhi, max_eq_right hlo]
  have hdJ : Integrable
      (fun g : SO3 => supportFun unitHemisphere (rotVec g e2) • rotVec g e2) mu := by
    have hcg : Continuous (fun g : SO3 => rotVec g e2) :=
      (cRL _)
    have hc : Continuous (fun g : SO3 => phi ((rotVec g e2) 2) • rotVec g e2) :=
      (haZ.comp ((cAp 2).comp hcg)).smul hcg
    simpa only [← hcV] using iSO3V hc
  obtain ⟨hz, hze, hz_perp⟩ := so3_half e2 he2
  have hcQ : ∀ i : Fin 3, i ≠ 2 → ∀ u : Vec3, (rotVec hz u) i = -u i := fun i hi u => by
    let ei : Vec3 := single i (1 : ℝ)
    have hiei : inner ℝ ei e2 = 0 := by
      rw [v3_inn]
      have h20 : ei 2 = 0 := by simp only [ei, single, single_apply, if_neg (Ne.symm hi)]
      simp only [h20, e2, single, single_apply, isValue, reduceEq,
        ↓reduceIte, mul_zero, zero_mul, add_zero]
    have h1 : ∀ w : Vec3, w i = inner ℝ w ei := fun w => by
      rw [v3_inn]; dsimp only [ei]; clear hi hiei
      fin_cases i <;> simp [single]
    have hfl : inner ℝ (rotVec hz u) ei = inner ℝ u (rotVec hz⁻¹ ei) := by
      rw [← rot_inn hz u (rotVec hz⁻¹ ei), rot_invR]
    rw [h1 (rotVec hz u), h1 u, hfl]
    have hinv : rotVec hz⁻¹ ei = -ei := by
      have hzei : rotVec hz ei = -ei := by rw [hz_perp ei, hiei, mul_zero, zero_smul, zero_sub]
      have := congr_arg (rotVec hz⁻¹) hzei
      rw [rot_invL, rot_neg] at this; exact neg_eq_iff_eq_neg.mp this.symm
    rw [hinv, inner_neg_right]
  have hz2 : ∀ u : Vec3, (rotVec hz u) 2 = u 2 := fun u => by
    have h1 : ∀ w : Vec3, w 2 = inner ℝ w e2 := fun w => by
      rw [v3_inn]
      simp only [e2, single, single_apply, isValue, reduceEq,
        ↓reduceIte, mul_one, mul_zero, zero_add]
    rw [h1 (rotVec hz u), h1 u, ← hze, rot_inn, hze]
  have hvan : ∀ i : Fin 3, i ≠ 2 →
      (∫ g : SO3, phi ((rotVec g e2) 2) * (rotVec g e2) i ∂mu) = 0 := fun i hi => by
    have hmp : MeasurePreserving (fun g : SO3 => hz * g) mu mu :=
      ⟨measurable_const.mul measurable_id, map_mul_left_eq_self mu hz⟩
    have hself : (∫ g : SO3, phi ((rotVec g e2) 2) * (rotVec g e2) i ∂mu) =
        -(∫ g : SO3, phi ((rotVec g e2) 2) * (rotVec g e2) i ∂mu) := by
      conv_lhs => rw [← hmp.integral_comp (Homeomorph.mulLeft hz).measurableEmbedding]
      have hfn : (fun g : SO3 => phi ((rotVec (hz * g) e2) 2) * (rotVec (hz * g) e2) i) =
          fun g : SO3 => -(phi ((rotVec g e2) 2) * (rotVec g e2) i) := funext fun g => by
        rw [rot_mul, hz2, hcQ i hi, mul_neg]
      exact (congr_arg (fun k : SO3 → ℝ => ∫ g, k g ∂mu) hfn).trans (integral_neg _)
    linarith
  have hi2 : (∫ g : SO3, phi ((rotVec g e2) 2) * (rotVec g e2) 2 ∂mu) = 1 / 12 := by
    have h2eq : ∀ g : SO3, (rotVec g e2) 2 = inner ℝ (rotVec g e2) e2 := fun g => by
      rw [v3_inn]
      simp only [e2, single, single_apply, isValue, reduceEq,
        ↓reduceIte, mul_one, mul_zero, zero_add]
    simp_rw [h2eq]; have hcont : Continuous (fun t : ℝ => phi t * t) := haZ.mul continuous_id
    have harch := sAr mu e2 e2 he2 he2 (fun t => phi t * t) hcont
    rw [harch, smul_eq_mul, integral_Icc_eq_integral_Ioc]
    have hsp : Ioc (-1 : ℝ) 1 = Ioc (-1) 0 ∪ Ioc 0 1 :=
      (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Ioc (-1 : ℝ) 0) (Ioc 0 1) :=
      disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
    rw [hsp, setIntegral_union hdisj measurableSet_Ioc
        ((hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        ((hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self),
      ← integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      ← integral_of_le zero_le_one]
    have hcX : (∫ t in (-1 : ℝ)..0, phi t * t) = -(1 / 3 : ℝ) := by
      have hcn : (∫ s in (0 : ℝ)..1, phi (-s) * (-s)) = ∫ t in (-1 : ℝ)..0, phi t * t := by
        simpa only [neg_zero] using
          intervalIntegral.integral_comp_neg (fun t => phi t * t) (a := (0 : ℝ)) (b := 1)
      rw [← hcn]
      have hcg : (∫ s in (0 : ℝ)..1, phi (-s) * (-s)) =
          ∫ s in (0 : ℝ)..1, -(s * sqrt (1 - s ^ 2)) :=
        intervalIntegral.integral_congr_ae (of_forall fun s hs => by
          rw [uIoc_of_le zero_le_one] at hs
          have hn : ¬ (0 : ℝ) ≤ -s := by linarith [hs.1]
          dsimp only [phi]
          rw [if_neg hn, min_eq_right (by linarith [hs.1]), max_eq_right (by linarith [hs.2]),
            neg_sq]; ring)
      have hs1 := (semi_tr zero_le_one).2.1; simp only [one_pow, mul_one] at hs1
      rw [hcg, intervalIntegral.integral_neg, hs1]
    have hcy : (∫ t in (0 : ℝ)..1, phi t * t) = 1 / 2 := by
      have hcg : (∫ t in (0 : ℝ)..1, phi t * t) = ∫ t in (0 : ℝ)..1, t ^ 1 :=
        ivcg fun t ht => by
          rw [uIcc_of_le zero_le_one] at ht; dsimp only [phi]; rw [if_pos ht.1, one_mul, pow_one]
      rw [hcg, ivl_pow 1 1]; norm_num
    rw [hcX, hcy]; norm_num
  have hci : ∀ (v : SO3 → Vec3), Integrable v mu → ∀ j : Fin 3,
      (∫ g : SO3, v g ∂mu) j = ∫ g : SO3, (v g) j ∂mu := fun v hv j => by
    let ej : Vec3 := single j 1
    have hpt : ∀ w : Vec3, inner ℝ ej w = w j := fun w => by
      rw [v3_inn]; fin_cases j <;> simp [ej, single]
    rw [← hpt]; simpa only [innerSL_apply_apply, hpt] using
      (ContinuousLinearMap.integral_comp_comm (innerSL ℝ ej) hv).symm
  ext i; rw [steinerPoint, smul_apply, smul_eq_mul, hci _ hdJ i]
  have hpi : (fun g : SO3 => (supportFun unitHemisphere (rotVec g e2) • rotVec g e2) i) =
      fun g : SO3 => phi ((rotVec g e2) 2) * (rotVec g e2) i := funext fun g => by
    rw [smul_apply, smul_eq_mul, hcV]
  rw [hpi]
  have hs (j : Fin 3) : (single 2 (1 : ℝ) : Vec3) j = if j = 2 then 1 else 0 := by
    simp only [single, single_apply]
  rw [smul_apply, smul_eq_mul, hs i]
  fin_cases i
  · simp only [Fin.zero_eta, isValue, reduceEq, ↓reduceIte, mul_zero]
    rw [hvan 0 (by omega), mul_zero]
  · simp only [Fin.mk_one, isValue, reduceEq, ↓reduceIte, mul_zero]
    rw [hvan 1 (by omega), mul_zero]
  · simp only [Fin.reduceFinMk, ↓reduceIte, mul_one]; rw [hi2]; norm_num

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
  intro K e2 rhoK cK; obtain ⟨hconv, hcpt, hintK, _, hp0⟩ := hemi_pr
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bds; have hm0 := hMm (le_rfl : (0 : ℝ) ≤ 0)
  have hV0 : hemiVolPoly 0 = 2 / 3 := by simp only [hemiVolPoly]; norm_num
  have hM0 : hemiMomPoly 0 = 1 / 4 := by simp only [hemiMomPoly]; norm_num
  have hq0 : hemiQuadParam 0 = -(9 / 64 : ℝ) := by simp only [hemiQuadParam, hV0, hM0]; norm_num
  have hvolK : volume.real K = 2 / 3 * pi := by have := hm0.1; rw [hp0, hV0] at this; linarith
  obtain ⟨htmK, hcmK0, hqcK0⟩ := hm0.2.2.2 rho0 hrho0
  have haN : indicator (paintBody K 0) (fun _ => rho0) = rhoK := by dsimp only [rhoK, K]; rw [hp0]
  have hcJ : cK = (3 / 8 : ℝ) • e2 := by
    dsimp only [cK]; rw [← haN, hcmK0, hM0, hV0]; congr 1; norm_num
  have haK : ∀ q : ℝ, frobNormSq (diagonal ![-q, -q, 2 * q]) = 6 * q ^ 2 := fun q => by
    dsimp only [frobNormSq]; simp_rw [sum_univ_three]
    simp only [isValue, diagonal_apply_eq, diagonal_apply_ne, ne_eq, reduceEq,
      not_false_eq_true, cons_val_zero, cons_val_one, cons_val]; ring
  have hbC : ∀ q d : ℝ,
      quadForm (diagonal ![-q, -q, 2 * q]) (d • e2) = 2 * q * d ^ 2 := fun q d => by
    dsimp only [quadForm, e2, single]; simp_rw [sum_univ_three, PiLp.smul_apply, single_apply]
    simp only [isValue, diagonal_apply_eq, diagonal_apply_ne, ne_eq, reduceEq, not_false_eq_true,
      ↓reduceIte, cons_val_zero, cons_val_one, cons_val, smul_eq_mul]; ring
  have hc3K : quadrupoleDipoleCoeff rhoK cK = -(729 / 163840 : ℝ) := by
    simp only [quadrupoleDipoleCoeff]; dsimp only [cK]
    rw [sub_self, show (0 : Vec3) = (0 : ℝ) • e2 from (zero_smul ℝ e2).symm,
      ← haN, hqcK0, haK, hbC, hq0]; norm_num
  have hst : steinerPoint K mu = (1 / 4 : ℝ) • e2 := st_hemi mu
  have hanti : ∀ r1 r2 : ℝ, 0 ≤ r1 → r1 < r2 →
      hemiMomPoly r2 / hemiVolPoly r2 < hemiMomPoly r1 / hemiVolPoly r1 := fun r1 r2 hr1 hlt => by
    rw [div_lt_div_iff₀ (hVp (hr1.trans hlt.le)) (hVp hr1)]
    have hfac : hemiMomPoly r1 * hemiVolPoly r2 - hemiMomPoly r2 * hemiVolPoly r1 =
        (r2 - r1) * (1 / 12 + (pi / 8 - 1 / 6) * (r1 + r2) +
          1 / 9 * (r1 ^ 2 + r1 * r2 + r2 ^ 2) + (pi / 2 - 1) * (r1 * r2) +
          1 / 3 * (r1 * r2 * (r1 + r2)) + (2 / 3 - pi / 6) * (r1 ^ 2 * r2 ^ 2)) := by
      dsimp only [hemiMomPoly, hemiVolPoly]; ring
    have hr2 : 0 ≤ r2 := hr1.trans hlt.le
    have hp1 : 0 ≤ (pi / 8 - 1 / 6) * (r1 + r2) := mnn (by linarith) (add_nonneg hr1 hr2)
    have hp2 : 0 ≤ 1 / 9 * (r1 ^ 2 + r1 * r2 + r2 ^ 2) := by positivity
    have hp3 : 0 ≤ (pi / 2 - 1) * (r1 * r2) := mnn (by linarith) (mnn hr1 hr2)
    have hp4 : 0 ≤ 1 / 3 * (r1 * r2 * (r1 + r2)) := by positivity
    have hp5 : 0 ≤ (2 / 3 - pi / 6) * (r1 ^ 2 * r2 ^ 2) := mnn (by linarith) (by positivity)
    have hpos : 0 < hemiMomPoly r1 * hemiVolPoly r2 - hemiMomPoly r2 * hemiVolPoly r1 := by
      rw [hfac]; exact mul_pos (sub_pos.mpr hlt) (by linarith)
    linarith
  have hbounds : ∀ r : ℝ, 0 < r → (1 / 4 : ℝ) < hemiMomPoly r / hemiVolPoly r ∧
      hemiMomPoly r / hemiVolPoly r < (3 / 8 : ℝ) := fun r hr => by
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (hVp hr.le)]
      have : hemiMomPoly r - 1 / 4 * hemiVolPoly r =
          1 / 12 + 1 / 4 * r + (1 / 2 - pi / 8) * r ^ 2 := by
        dsimp only [hemiMomPoly, hemiVolPoly]; ring
      have : 0 ≤ (1 / 2 - pi / 8) * r ^ 2 := mnn (by linarith) (s0n r)
      linarith
    · have := hanti 0 r le_rfl hr; rw [hM0, hV0] at this; linarith
  have haG : Tendsto (fun r : ℝ => r⁻¹) atTop (nhds (0 : ℝ)) := tendsto_inv_atTop_zero
  have hak : ∀ k : ℕ, 0 < k →
      Tendsto (fun r : ℝ => (r ^ k)⁻¹) atTop (nhds (0 : ℝ)) := fun k hk => by
    simpa only [inv_pow, zero_pow hk.ne'] using haG.pow k
  have hp3T (a b c d : ℝ) :
      Tendsto (fun r : ℝ => (a + b * r + c * r ^ 2 + d * r ^ 3) / r ^ 3) atTop (nhds d) := by
    have h1 : Tendsto (fun r : ℝ => a * (r ^ 3)⁻¹ + b * (r ^ 2)⁻¹ + c * r⁻¹ + d)
        atTop (nhds (a * 0 + b * 0 + c * 0 + d)) :=
      ((((hak 3 (bL rfl)).const_mul a).add ((hak 2 (bL rfl)).const_mul b)).add
        (haG.const_mul c)).add tendsto_const_nhds
    simp only [mul_zero, add_zero, zero_add] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun r hr => ?_⟩)
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    dsimp only; rw [eq_div_iff (pnz 3 hr0), add_mul, add_mul, add_mul,
      mul_assoc a, ic0 (pnz 3 hr0),
      show b * (r ^ 2)⁻¹ * r ^ 3 = b * r * ((r ^ 2)⁻¹ * r ^ 2) by ring,
      ic0 (pnz 2 hr0),
      show c * r⁻¹ * r ^ 3 = c * r ^ 2 * (r⁻¹ * r) by ring, ic0 hr0]; ring
  have hef : Tendsto (fun r : ℝ => hemiVolPoly r / r ^ 3) atTop (nhds (4 / 3 : ℝ)) :=
    hp3T (2 / 3) 3 (2 + pi / 2) (4 / 3)
  have hgn : Tendsto (fun r : ℝ => hemiMomPoly r / r ^ 3) atTop (nhds (1 / 3 : ℝ)) := by
    simpa only [hemiMomPoly, one_mul] using hp3T (1 / 4) 1 1 (1 / 3)
  have hbs : Tendsto (fun r : ℝ => hemiMomPoly r / hemiVolPoly r) atTop (nhds (1 / 4 : ℝ)) := by
    have hq := hgn.div hef (by norm_num)
    rw [show (1 / 3 : ℝ) / (4 / 3) = 1 / 4 by norm_num] at hq
    refine hq.congr' (eventually_atTop.mpr ⟨1, fun r hr => ?_⟩)
    dsimp only [Pi.div_apply]
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ (pnz 3 (zero_lt_one.trans_le hr).ne')]
  have hcl : Tendsto (fun r : ℝ => setCentroid (paintBody K r))
      atTop (nhds (steinerPoint K mu)) := by
    rw [hst]; exact (hbs.smul_const e2).congr' (eventually_atTop.mpr ⟨0, fun r hr =>
      ((hMm hr).2.2.1).symm⟩)
  have ham : ∀ r : ℝ, 0 < r →
      paintDensity K r rhoK rho0 = indicator (paintBody K r) (fun _ => rho0) := fun r _ => by
    funext x; dsimp only [paintDensity, rhoK]
    have hsub : K ⊆ paintBody K r := fun _ hy => Or.inl hy
    by_cases hxK : x ∈ K
    · simp only [indicator_of_mem hxK, indicator_of_mem (hsub hxK),
        indicator_of_notMem (fun h : x ∈ paintBody K r \ K => h.2 hxK), add_zero]
    · by_cases hxG : x ∈ paintBody K r
      · rw [indicator_of_notMem hxK, indicator_of_mem hxG,
          indicator_of_mem (show x ∈ paintBody K r \ K from ⟨hxG, hxK⟩), zero_add]
      · simp only [indicator_of_notMem hxK, indicator_of_notMem hxG,
          indicator_of_notMem (fun h : x ∈ paintBody K r \ K => hxG h.1), add_zero]
  have haE : ∀ r : ℝ, 0 < r →
      let rhoG := paintDensity K r rhoK rho0
      let cz := hemiMomPoly r / hemiVolPoly r; let qc := hemiQuadParam r
      centerOfMass rhoG = cz • e2 ∧
      centralQuadrupole rhoG = diagonal ![-qc, -qc, 2 * qc] ∧
      qc < -(9 / 64 : ℝ) ∧
      quadrupoleDipoleCoeff rhoG cK =
        -(9 / 40 : ℝ) * qc ^ 2 + (3 / 10 : ℝ) * qc * (cz - 3 / 8) ^ 2 ∧
      quadrupoleDipoleCoeff rhoG cK < -(729 / 163840 : ℝ) := fun r hr => by
    obtain ⟨_, hcmG, hqcG⟩ := (hMm hr.le).2.2.2 rho0 hrho0; rw [← ham r hr] at hcmG hqcG
    have hVp : 0 < hemiVolPoly r := hVp hr.le
    have hcR : hemiQuadParam r < -(9 / 64 : ℝ) := by
      let Lr : ℝ := r / 4 + pi / 4 * r ^ 2 + 2 / 3 * r ^ 3 + pi / 16 * r ^ 4
      have hdiff : (Lr * hemiVolPoly r + hemiMomPoly r ^ 2) - 9 / 64 * hemiVolPoly r ^ 2 =
          5 / 48 * r + (39 / 64 + 7 / 96 * pi) * r ^ 2 +
          (169 / 144 + 29 / 64 * pi) * r ^ 3 +
          (37 / 16 + 25 / 96 * pi + 23 / 256 * pi ^ 2) * r ^ 4 +
          (5 / 4 + 2 / 3 * pi) * r ^ 5 +
          (3 / 4 + 1 / 8 * pi + 1 / 32 * pi ^ 2) * r ^ 6 +
          1 / 12 * pi * r ^ 7 := by
        dsimp only [Lr, hemiVolPoly, hemiMomPoly]; ring
      have hdp : 0 < (Lr * hemiVolPoly r + hemiMomPoly r ^ 2) - 9 / 64 * hemiVolPoly r ^ 2 := by
        rw [hdiff]; positivity
      have hhp : hemiQuadParam r =
          -(Lr * hemiVolPoly r + hemiMomPoly r ^ 2) / hemiVolPoly r ^ 2 := by
        dsimp only [hemiQuadParam]; rw [div_pow, eq_div_iff (pnz 2 hVp.ne'), sub_mul,
          div_mul_cancel₀ _ (pnz 2 hVp.ne'), neg_div, sq (hemiVolPoly r), neg_mul, ← mul_assoc,
          div_mul_cancel₀ _ hVp.ne']; ring
      rw [hhp, div_lt_iff₀ (sq_pos_of_pos hVp)]; linarith
    have hc3G : quadrupoleDipoleCoeff (paintDensity K r rhoK rho0) cK =
        -(9 / 40 : ℝ) * hemiQuadParam r ^ 2 +
          (3 / 10 : ℝ) * hemiQuadParam r * (hemiMomPoly r / hemiVolPoly r - 3 / 8) ^ 2 := by
      simp only [quadrupoleDipoleCoeff, hqcG, hcmG, hcJ, show (hemiMomPoly r / hemiVolPoly r) •
        single 2 (1 : ℝ) - (3 / 8 : ℝ) • e2 =
        (hemiMomPoly r / hemiVolPoly r - 3 / 8) • e2 from (sub_smul _ _ e2).symm,
        haK, hbC]; ring
    have hbz : quadrupoleDipoleCoeff (paintDensity K r rhoK rho0) cK < -(729 / 163840 : ℝ) := by
      rw [hc3G]
      have hqsq : (9 / 64 : ℝ) ^ 2 < hemiQuadParam r ^ 2 := by
        rw [← neg_sq (hemiQuadParam r)]
        exact pow_lt_pow_left₀ (by linarith) (by norm_num) two_ne_zero
      have hle0 : (3 / 10 : ℝ) * hemiQuadParam r *
          (hemiMomPoly r / hemiVolPoly r - 3 / 8) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (s0n _)
      linarith
    exact ⟨hcmG, hqcG, hcR, hc3G, hbz⟩
  have hpart3 : ∀ r : ℝ, 0 < r →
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
        radialShift rhoK cK r0 mu < 0) := fun r hr => by
    obtain ⟨hcmG, hqcG, hcR, hc3G, hbz⟩ := haE r hr
    let rhoG := paintDensity K r rhoK rho0; let R : ℝ := 1 + r + 3 / 8
    have hRp : 0 < R := by dsimp only [R]; linarith only [hr]
    have hfI : ‖cK‖ = 3 / 8 := by
      rw [hcJ, norm_smul, show ‖e2‖ = 1 by
        simp only [e2, single, norm_single, norm_eq_abs, abs_one]]
      norm_num
    have hcO : Integrable rhoK :=
      (continuousOn_const.integrableOn_compact hcpt).integrable_indicator
        hcpt.isClosed.measurableSet
    have hdZ : ∀ x, 0 ≤ rhoK x := fun x => indicator_nonneg (fun _ _ => hrho0.le) x
    have hbG : ∀ x, R < ‖x - cK‖ → rhoK x = 0 := fun x hx => indicator_of_notMem (fun hm => by
      have h1 : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hm.1
      have := (norm_sub_le x cK).trans (add_le_add h1 hfI.le)
      dsimp only [R] at hx; linarith only [this, hx, hr]) _
    have hdh : 0 < totalMass rhoK := by rw [← haN, htmK, hV0]; positivity
    have hGcpt : IsCompact (paintBody K r) := by
      rw [pBm hcpt.isClosed hr.le]; exact cMk hcpt (kCB 0 r)
    have hdo : Integrable rhoG := by
      dsimp only [rhoG]; rw [ham r hr]
      exact (continuousOn_const.integrableOn_compact hGcpt).integrable_indicator
        hGcpt.isClosed.measurableSet
    have hen : ∀ x, 0 ≤ rhoG x := fun x => by
      dsimp only [rhoG]; rw [ham r hr]; exact indicator_nonneg (fun _ _ => hrho0.le) x
    have hbD : ∀ x, R < ‖x - cK‖ → rhoG x = 0 := fun x hx => by
      dsimp only [rhoG]; rw [ham r hr]; refine indicator_of_notMem (fun hm => ?_) _
      rw [pBm hcpt.isClosed hr.le] at hm; obtain ⟨y, hy, w, hw, rfl⟩ := hm
      rw [mem_closedBall, dist_zero_right] at hw
      have hy1 : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy.1
      have h1 : ‖y + w - cK‖ ≤ 1 + r + 3 / 8 := (norm_sub_le (y + w) cK).trans
          (add_le_add ((norm_add_le y w).trans (add_le_add hy1 hw)) hfI.le)
      dsimp only [R] at hx; linarith
    have haa : 0 < totalMass rhoG := by
      dsimp only [rhoG]; rw [ham r hr, ((hMm hr.le).2.2.2 rho0 hrho0).1]
      exact mul_pos (mul_pos hrho0 pi_pos) (hVp hr.le)
    have huK := universal_quadrupole_dipole_asymptotic mu rhoK gConst mExt R cK
      hcO hdZ hbG hdh hg hmE hRp.le
    have huG := universal_quadrupole_dipole_asymptotic mu rhoG gConst mExt R cK
      hdo hen hbD haa hg hmE hRp.le
    let gap : ℝ := -(729 / 163840 : ℝ) - quadrupoleDipoleCoeff rhoG cK
    have hgap : 0 < gap := sub_pos.mpr hbz
    obtain ⟨D1, hD1, hD1p⟩ := huK.2.2.2.2 (by rw [hc3K]; norm_num)
    obtain ⟨D2, _, hD2p⟩ := huG.2.2.2.2 (by linarith)
    let D0 : ℝ := max (max D1 D2) (max (40 * R + 1) (800000000 * R ^ 5 / gap + 1))
    refine ⟨hcmG, hqcG, hcR, hc3G, hbz, D0,
      lt_of_lt_of_le hD1 ((le_max_left _ _).trans (le_max_left _ _)), fun r0 hD => ?_⟩
    have h1 : D1 ≤ ‖cK - r0‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hD
    have h2 : D2 ≤ ‖cK - r0‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hD
    have h3 : 40 * R + 1 ≤ ‖cK - r0‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hD
    have h4 : 800000000 * R ^ 5 / gap + 1 ≤ ‖cK - r0‖ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hD
    have hDp : 0 < ‖cK - r0‖ := by linarith only [h3, hRp]
    have hfK := (huK.2.1 r0 hDp (by linarith only [h3])).1
    have hfG := (huG.2.1 r0 hDp (by linarith only [h3])).1
    rw [hc3K] at hfK
    have herr : 400000000 * R ^ 5 / ‖cK - r0‖ ^ 4 < gap / ‖cK - r0‖ ^ 3 := by
      rw [div_lt_div_iff₀ (pow_pos hDp 4) (pow_pos hDp 3)]
      have hlt : 400000000 * R ^ 5 < ‖cK - r0‖ * gap :=
        (div_lt_iff₀ hgap).mp (by
          have : 0 < 400000000 * R ^ 5 / gap := by positivity
          have : 800000000 * R ^ 5 / gap = 2 * (400000000 * R ^ 5 / gap) := by ring
          linarith)
      have := mul_lt_mul_of_pos_right hlt (pow_pos hDp 3); linarith
    have hfH : radialShift rhoG cK r0 mu < radialShift rhoK cK r0 mu := by
      have hk := (abs_le.mp hfK).1; have hg' := (abs_le.mp hfG).2
      have hgd : gap / ‖cK - r0‖ ^ 3 = -(729 / 163840 : ℝ) / ‖cK - r0‖ ^ 3 -
            quadrupoleDipoleCoeff rhoG cK / ‖cK - r0‖ ^ 3 := sub_div _ _ _
      have he2' : 200000000 * R ^ 5 / ‖cK - r0‖ ^ 4 + 200000000 * R ^ 5 / ‖cK - r0‖ ^ 4 =
          400000000 * R ^ 5 / ‖cK - r0‖ ^ 4 := by ring
      linarith only [hk, hg', hgd, he2', herr]
    have hneGK : avgCenterOfGravity rhoG gConst mExt r0 cK mu ≠
        avgCenterOfGravity rhoK gConst mExt r0 cK mu := fun heq => by
      have hcG := (aCr mu hdo hen hbD haa hg hmE hRp.le (by linarith only [h3, hRp])).1
      have hcK := (aCr mu hcO hdZ hbG hdh hg hmE hRp.le (by linarith only [h3, hRp])).1
      have hsub : (radialShift rhoG cK r0 mu - radialShift rhoK cK r0 mu) •
          outwardUnit cK r0 = 0 := by rw [sub_smul, ← hcG, ← hcK, heq, sub_self]
      have hno : outwardUnit cK r0 ≠ 0 := by
        simp only [outwardUnit, ne_eq, smul_eq_zero, inv_eq_zero, norm_eq_zero, sub_eq_zero]
        have hne' : cK ≠ r0 := fun h => by rw [h, sub_self, norm_zero] at hDp; exact lt_irrefl 0 hDp
        exact not_or.mpr ⟨hne', hne'⟩
      rcases smul_eq_zero.mp hsub with h0 | h0
      · linarith only [h0, hfH]
      · exact hno h0
    exact ⟨(hD1p r0 h1).1, (hD2p r0 h2).1, hneGK, hfH, (hD1p r0 h1).2.2 (by rw [hc3K]; norm_num)⟩
  have hpart4 : Tendsto (fun r : ℝ => quadrupoleDipoleCoeff (paintDensity K r rhoK rho0) cK / r ^ 2)
      atTop (nhds (-(81 * pi ^ 2 / 163840 : ℝ))) := by
    have hfT : Tendsto (fun r : ℝ =>
          (r / 4 + pi / 4 * r ^ 2 + 2 / 3 * r ^ 3 + pi / 16 * r ^ 4) / r ^ 4)
        atTop (nhds (pi / 16 : ℝ)) :=
      (hp3T (1 / 4) (pi / 4) (2 / 3) (pi / 16)).congr' (eventually_atTop.mpr ⟨1, fun r hr => by
        have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
        dsimp only; rw [← mul_div_mul_right _ (r ^ 3) hr0, ← pow_succ]; congr 1; ring⟩)
    have hdY : Tendsto (fun r : ℝ => hemiQuadParam r / r) atTop (nhds (-(3 * pi / 64 : ℝ))) := by
      have hcomb := (hfT.div hef (by norm_num)).neg.sub ((hbs.pow 2).mul haG)
      have hval : -((pi / 16 : ℝ) / (4 / 3)) - (1 / 4 : ℝ) ^ 2 * 0 = -(3 * pi / 64 : ℝ) := by ring
      rw [hval] at hcomb; refine hcomb.congr' (eventually_atTop.mpr ⟨1, fun r hr => ?_⟩)
      have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
      let N : ℝ := r / 4 + pi / 4 * r ^ 2 + 2 / 3 * r ^ 3 + pi / 16 * r ^ 4
      dsimp only [hemiQuadParam, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, Pi.mul_apply,
        Pi.pow_apply]
      change -(N / r ^ 4 / (hemiVolPoly r / r ^ 3)) - _ = (-N / hemiVolPoly r - _) / r
      rw [sub_div, neg_div, neg_div, mul_comm (_ ^ 2) r⁻¹, inv_mul_eq_div]
      refine congr_arg₂ (· - ·) (congr_arg Neg.neg ?_) rfl
      rw [show N / r ^ 4 = N / r / r ^ 3 by rw [div_div, ← pow_succ'], div_div_eq_mul_div,
        div_mul_cancel₀ _ (pnz 3 hr0), div_div, mul_comm r, ← div_div]
    have heo := ((hdY.pow 2).const_mul (-(9 / 40 : ℝ))).add ((hdY.const_mul (3 / 10 : ℝ)).mul
        (((hbs.sub (tendsto_const_nhds (x := (3 / 8 : ℝ)))).pow 2).mul haG))
    have hval : -(9 / 40 : ℝ) * (-(3 * pi / 64 : ℝ)) ^ 2 +
        (3 / 10 : ℝ) * (-(3 * pi / 64 : ℝ)) * (((1 / 4 : ℝ) - 3 / 8) ^ 2 * 0) =
        -(81 * pi ^ 2 / 163840 : ℝ) := by ring
    rw [hval] at heo; refine heo.congr' (eventually_atTop.mpr ⟨1, fun r hr => ?_⟩)
    have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hq2 (q d : ℝ) : -(9 / 40 : ℝ) * (q / r) ^ 2 + 3 / 10 * (q / r) * (d ^ 2 * r⁻¹) =
        (-(9 / 40 : ℝ) * q ^ 2 + 3 / 10 * q * d ^ 2) / r ^ 2 := by
      simp only [div_eq_mul_inv, mul_pow]; ring
    dsimp only; rw [(haE r hrp).2.2.2.1]; exact hq2 _ _
  exact ⟨⟨hconv, hcpt, hintK, hvolK, hcJ, hst, hq0, hc3K⟩,
    ⟨fun r hr => ⟨(hMm hr).1, (hMm hr).2.2.1⟩, hanti, hbounds, hcl⟩, hpart3, hpart4⟩

/-! ### 8: Complete negative resolution of MathOverflow #516065 -/
private noncomputable def zfS (a x : Vec3) : ℝ :=
  indicator (closedBall a 4) (fun _ => (1 : ℝ)) x - indicator (closedBall a 2) (fun _ => (8 : ℝ)) x
private lemma ball_vm (a : Vec3) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (closedBall a R) = 4 / 3 * pi * R ^ 3 ∧
    (∫ x in closedBall a R, x) = (4 / 3 * pi * R ^ 3) • a := by
  have hv : volume.real (closedBall a R) = 4 / 3 * pi * R ^ 3 := by
    rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, toReal_mul,
      toReal_pow, toReal_ofReal hR, toReal_ofReal (by positivity)]; ring
  have hsub0 : (∫ x in closedBall a R, (x - a)) = 0 := by
    have hmp : MeasurePreserving (fun x : Vec3 => (2 : ℝ) • a - x) volume volume := by
      rw [show (fun x : Vec3 => (2 : ℝ) • a - x) = fun x => -x + (2 : ℝ) • a from
        funext fun _ => by abel]
      exact (measurePreserving_add_right volume _).comp (Measure.measurePreserving_neg volume)
    have hself : (∫ x in closedBall a R, (x - a)) = -(∫ x in closedBall a R, (x - a)) := by
      conv_lhs => rw [← iiV mCB,
        ← hmp.integral_comp (Homeomorph.subLeft ((2 : ℝ) • a)).measurableEmbedding]
      have hfn : (fun x : Vec3 => indicator (closedBall a R) (fun y => y - a) ((2 : ℝ) • a - x)) =
          fun x : Vec3 => -indicator (closedBall a R) (fun y => y - a) x := by
        funext x
        have h1 : (2 : ℝ) • a - x - a = -(x - a) := by rw [two_smul]; abel
        have hiff : (2 : ℝ) • a - x ∈ closedBall a R ↔ x ∈ closedBall a R := by
          simp only [mem_closedBall, dist_eq_norm, h1, norm_neg]
        by_cases hx : x ∈ closedBall a R
        · rw [indicator_of_mem (hiff.mpr hx), indicator_of_mem hx, h1]
        · rw [indicator_of_notMem (mt hiff.mp hx), indicator_of_notMem hx, neg_zero]
      simp_rw [hfn]; rw [integral_neg, iiV mCB]
    ext i; have := congr_arg (fun v : Vec3 => v i) hself
    simp only [neg_apply] at this; rw [zero_apply]; linarith
  have hc := kCB a R
  have hca : IntegrableOn (fun _ : Vec3 => a) (closedBall a R) :=
    continuousOn_const.integrableOn_compact hc
  have hd := isubV (continuousOn_id.integrableOn_compact hc) hca
  change (∫ x in closedBall a R, (x - a)) = _ at hd
  rw [hsub0, setIntegral_const, hv, eq_comm, sub_eq_zero] at hd; exact ⟨hv, hd⟩
private lemma zfProps (a : Vec3) : Integrable (zfS a) ∧ (∀ x, 4 < ‖x - a‖ → zfS a x = 0) ∧
    totalMass (zfS a) = 0 ∧
    (∫ x : Vec3, zfS a x • x) = 0 ∧
    (∀ (gConst mExt : ℝ) (r0 : Vec3), 4 < ‖a - r0‖ →
      (∫ x : Vec3, zfS a x • newtonField gConst mExt r0 x) = 0) := by
  have hi4 : Integrable (indicator (closedBall a 4) (fun _ => (1 : ℝ))) :=
    (continuousOn_const.integrableOn_compact (kCB a 4)).integrable_indicator mCB
  have hi2 : Integrable (indicator (closedBall a 2) (fun _ => (8 : ℝ))) :=
    (continuousOn_const.integrableOn_compact (kCB a 2)).integrable_indicator mCB
  have hint : Integrable (zfS a) := hi4.sub hi2
  have hsupp : ∀ x, 4 < ‖x - a‖ → zfS a x = 0 := fun x hx => by
    simp only [zfS, indicator_of_notMem (show x ∉ closedBall a 4 by
        rw [mem_closedBall, dist_eq_norm]; linarith),
      indicator_of_notMem (show x ∉ closedBall a 2 by
        rw [mem_closedBall, dist_eq_norm]; linarith), sub_self]
  have htm : totalMass (zfS a) = 0 := by
    simp only [totalMass, zfS]; rw [isubR hi4 hi2, iiR mCB, iiR mCB, scR, scR, (ball_vm a (n0 4)).1,
      (ball_vm a (n0 2)).1]; ring
  have hmom : (∫ x : Vec3, zfS a x • x) = 0 := by
    have hsm : ∀ (R c : ℝ), 0 ≤ R → Integrable (fun x : Vec3 => indicator (closedBall a R)
          (fun _ => c) x • x) ∧
        (∫ x : Vec3, indicator (closedBall a R) (fun _ => c) x • x) =
          (c * (4 / 3 * pi * R ^ 3)) • a := fun R c hR0 => by
      have heq : (fun x : Vec3 => indicator (closedBall a R) (fun _ => c) x • x) =
          indicator (closedBall a R) (fun x => c • x) := funext fun x => by
        by_cases hx : x ∈ closedBall a R <;>
          simp only [indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true, zero_smul]
      rw [heq]; refine ⟨((continuousOn_id.const_smul c).integrableOn_compact
        (kCB a R)).integrable_indicator mCB, ?_⟩
      rw [iiV mCB, isV, (ball_vm a hR0).2, smul_smul]
    simp only [zfS, sub_smul]
    rw [isubV (hsm 4 1 (by norm_num)).1 (hsm 2 8 (by norm_num)).1,
      (hsm 4 1 (by norm_num)).2, (hsm 2 8 (by norm_num)).2, ← sub_smul]
    have : 1 * (4 / 3 * pi * 4 ^ 3) - 8 * (4 / 3 * pi * 2 ^ 3) = 0 := by ring
    rw [this, zero_smul]
  have hrad : ∀ g : SO3, ∀ x : Vec3, zfS a (a + rotVec g (x - a)) =
      zfS a x := fun g x => by
    have hm : ∀ R : ℝ, a + rotVec g (x - a) ∈ closedBall a R ↔ x ∈ closedBall a R := fun R => by
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, rNm]
    dsimp only [zfS]
    have hi : ∀ R c : ℝ, indicator (closedBall a R) (fun _ => c) (a + rotVec g (x - a)) =
        indicator (closedBall a R) (fun _ => c) x := fun R c => by
      by_cases h : x ∈ closedBall a R
      · rw [indicator_of_mem ((hm R).mpr h), indicator_of_mem h]
      · rw [indicator_of_notMem (mt (hm R).mp h), indicator_of_notMem h]
    rw [hi 4 1, hi 2 8]
  refine ⟨hint, hsupp, htm, hmom, fun gConst mExt r0 hdist => ?_⟩
  rw [sRd (zfS a) gConst mExt r0 a 4 hint hsupp hrad hdist, htm, zero_smul]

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
  refine ⟨?_, fun rho0 r hrho0 hr => ?_⟩
  · let a0 : Vec3 := single 0 (1 : ℝ)
    have ha0 : ‖a0‖ = 1 := by simp only [a0, single, norm_single, norm_eq_abs, abs_one]
    have hgY : a0 ≠ 0 := fun h => by rw [h, norm_zero] at ha0; norm_num at ha0
    let K : Set Vec3 := closedBall a0 4
    let rho0K : Vec3 → ℝ := indicator (closedBall (0 : Vec3) 3) (fun _ => (9 : ℝ))
    let rhoK : Vec3 → ℝ := fun x => rho0K x + zfS a0 x
    have hsub34 : closedBall (0 : Vec3) 3 ⊆ K := fun x hx => by
      rw [mem_closedBall, dist_zero_right] at hx; rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le x a0).trans (by rw [ha0]; linarith)
    have hsub23 : closedBall a0 2 ⊆ closedBall (0 : Vec3) 3 := fun x hx => by
      rw [mem_closedBall, dist_eq_norm] at hx; rw [mem_closedBall, dist_zero_right]
      have := norm_add_le (x - a0) a0; rw [sub_add_cancel, ha0] at this; linarith
    obtain ⟨hay, hsupp_sh, htm_sh, hmom_sh, _⟩ := zfProps a0
    have hint0 : Integrable rho0K := (continuousOn_const.integrableOn_compact
        (kCB (0 : Vec3) 3)).integrable_indicator
        mCB
    have hnn0 : ∀ x, 0 ≤ rho0K x := fun x => indicator_nonneg (fun _ _ => by norm_num) x
    have hsupp0 : ∀ x, 3 < ‖x - 0‖ → rho0K x = 0 := fun x hx => indicator_of_notMem (fun h => by
      rw [mem_closedBall, dist_zero_right] at h; rw [sub_zero] at hx; linarith) _
    have hrad0 : ∀ g : SO3, ∀ x : Vec3, rho0K (0 + rotVec g (x - 0)) = rho0K x := fun g x => by
      simp only [rho0K, zero_add, sub_zero]
      have hiff : rotVec g x ∈ closedBall (0 : Vec3) 3 ↔ x ∈ closedBall 0 3 := by
        simp only [mem_closedBall, dist_zero_right, rNm]
      by_cases hx : x ∈ closedBall (0 : Vec3) 3
      · rw [indicator_of_mem (hiff.mpr hx), indicator_of_mem hx]
      · rw [indicator_of_notMem (mt hiff.mp hx), indicator_of_notMem hx]
    have htm0 : totalMass rho0K = 324 * pi := by
      simp only [totalMass, rho0K, iiR mCB, scR, (ball_vm 0 (n0 3)).1]; ring
    have hag : 0 < totalMass rho0K := by rw [htm0]; positivity
    have hintK : Integrable rhoK := addI hint0 hay
    have hge1 : ∀ x ∈ K, (1 : ℝ) ≤ rhoK x := fun x hx => by
      dsimp only [rhoK, rho0K, zfS]; rw [indicator_of_mem hx]
      by_cases hx2 : x ∈ closedBall a0 2
      · rw [indicator_of_mem (hsub23 hx2), indicator_of_mem hx2]; norm_num
      · rw [indicator_of_notMem hx2]; linarith [hnn0 x]
    have hsuppK : ∀ x, x ∉ K → rhoK x = 0 := fun x hx => by
      dsimp only [rhoK, rho0K]; rw [indicator_of_notMem (fun h => hx (hsub34 h)),
        hsupp_sh x (lt_of_not_ge fun h => hx (by rwa [mem_closedBall, dist_eq_norm])), add_zero]
    have hnnK : ∀ x, 0 ≤ rhoK x := fun x => by
      by_cases hx : x ∈ K
      · linarith [hge1 x hx]
      · rw [hsuppK x hx]
    have htmK : totalMass rhoK = totalMass rho0K := by
      simp only [totalMass, rhoK]; rw [iaddR hint0 hay]; change _ + totalMass _ = _
      rw [htm_sh, add_zero]
    have hth6 := eccentric_painted_ball_phase_transition mu a0 0 4 3 gConst mExt rho0K
      hgY (by norm_num) (by norm_num) (by rw [sub_zero, ha0]; norm_num) hg hmE
      hint0 hnn0 hsupp0 hrad0 hag
    have hcm0 : centerOfMass rho0K = 0 := hth6.1.1
    have hcmK : centerOfMass rhoK = 0 := by
      have heY : Integrable (fun x : Vec3 => rho0K x • x) := by
        have heq : (fun x : Vec3 => rho0K x • x) =
            indicator (closedBall (0 : Vec3) 3) (fun x => (9 : ℝ) • x) :=
          funext fun x => by
            by_cases hx : x ∈ closedBall (0 : Vec3) 3 <;>
              simp only [rho0K, indicator_of_mem, indicator_of_notMem, hx,
                not_false_eq_true, zero_smul]
        rw [heq]; exact ((continuousOn_id.const_smul (9 : ℝ)).integrableOn_compact
          (kCB (0 : Vec3) 3)).integrable_indicator mCB
      have hdU : Integrable (fun x : Vec3 => zfS a0 x • x) := by
        have hbd : ∀ R c : ℝ, Integrable
            (fun x : Vec3 => indicator (closedBall a0 R) (fun _ => c) x • x) :=
          fun R c => by
            have heq : (fun x : Vec3 => indicator (closedBall a0 R) (fun _ => c) x • x) =
                indicator (closedBall a0 R) (fun x => c • x) := funext fun x => by
              by_cases hx : x ∈ closedBall a0 R <;>
                simp only [indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true, zero_smul]
            rw [heq]; exact ((continuousOn_id.const_smul c).integrableOn_compact
              (kCB a0 R)).integrable_indicator mCB
        simpa only [zfS, sub_smul] using subIV (hbd 4 1) (hbd 2 8)
      simp only [centerOfMass, htmK, rhoK, add_smul]
      rw [iaddV heY hdU, hmom_sh, add_zero]; exact hcm0
    have hew : ∀ (gC mE : ℝ) (r0 : Vec3) (g : SO3), 5 < ‖(0 : Vec3) - r0‖ → Integrable
          (fun x : Vec3 => rotatedDensity (zfS a0) 0 g x • newtonField gC mE r0 x) ∧
        (∫ x : Vec3, rotatedDensity (zfS a0) 0 g x • newtonField gC mE r0 x) = 0 := by
      intro gC mE r0 g hdist
      have hreq : rotatedDensity (zfS a0) 0 g = zfS (rotVec g a0) := by
        funext x; simp only [rotatedDensity, sub_zero, add_zero, zfS]
        have hm : ∀ R : ℝ, rotVec g⁻¹ x ∈ closedBall a0 R ↔
            x ∈ closedBall (rotVec g a0) R := fun R => by
          simp only [mem_closedBall, dist_eq_norm]
          rw [← rNm g (rotVec g⁻¹ x - a0), rot_sub, rot_invR]
        have hi : ∀ R c : ℝ, indicator (closedBall a0 R) (fun _ => c) (rotVec g⁻¹ x) =
            indicator (closedBall (rotVec g a0) R) (fun _ => c) x := fun R c => by
          by_cases h : x ∈ closedBall (rotVec g a0) R
          · rw [indicator_of_mem ((hm R).mpr h), indicator_of_mem h]
          · rw [indicator_of_notMem (mt (hm R).mp h), indicator_of_notMem h]
        rw [hi 4 1, hi 2 8]
      have hd4 : 4 < ‖rotVec g a0 - r0‖ := by
        have h1 : ‖(0 : Vec3) - r0‖ ≤ ‖rotVec g a0 - r0‖ + ‖rotVec g a0‖ := by
          simpa only [zero_sub, sub_sub_cancel_left] using
            norm_sub_le (rotVec g a0 - r0) (rotVec g a0)
        rw [rNm, ha0] at h1; linarith
      obtain ⟨his, hss, _, _, hfs⟩ := zfProps (rotVec g a0)
      have hea := iBF his hss gC mE (n0 4) hd4 1
      simp only [rot_one, add_sub_cancel] at hea; rw [hreq]; exact ⟨hea, hfs gC mE r0 hd4⟩
    have haI : ∀ (rhoA : Vec3 → ℝ) (R : ℝ),
        Integrable rhoA → (∀ x, R < ‖x - 0‖ → rhoA x = 0) → 5 ≤ R →
        totalMass (fun x => rhoA x + zfS a0 x) = totalMass rhoA ∧
        ∀ (gC mE : ℝ) (r0 : Vec3), R < ‖(0 : Vec3) - r0‖ → (∀ g : SO3,
            rotatedForce (fun x => rhoA x + zfS a0 x) gC mE r0 0 g =
              rotatedForce rhoA gC mE r0 0 g ∧
            effCenterOfGravity (fun x => rhoA x + zfS a0 x) gC mE r0 0 g =
              effCenterOfGravity rhoA gC mE r0 0 g) ∧
          avgCenterOfGravity (fun x => rhoA x + zfS a0 x) gC mE r0 0 mu =
            avgCenterOfGravity rhoA gC mE r0 0 mu := by
      intro rhoA R hiA hsA hR5
      have htmA : totalMass (fun x => rhoA x + zfS a0 x) = totalMass rhoA := by
        simp only [totalMass]; rw [iaddR hiA hay]; change _ + totalMass _ = _
        rw [htm_sh, add_zero]
      refine ⟨htmA, fun gC mE r0 hdist => ?_⟩
      have hfg : ∀ g : SO3, rotatedForce (fun x => rhoA x + zfS a0 x) gC mE r0 0 g =
            rotatedForce rhoA gC mE r0 0 g := fun g => by
        have h1 : Integrable
            (fun x : Vec3 => rotatedDensity rhoA 0 g x • newtonField gC mE r0 x) := by
          have hb := iBF hiA hsA gC mE (by linarith) hdist g; have hmp := mp_rot g⁻¹
          have hfn : (fun x : Vec3 => rotatedDensity rhoA 0 g x • newtonField gC mE r0 x) =
              (fun y : Vec3 => rhoA y • newtonField gC mE r0 (0 + rotVec g (y - 0))) ∘
                rotVec g⁻¹ := by
            funext x; simp only [comp_def, rotatedDensity, sub_zero, zero_add, add_zero, rot_invR]
          rw [hfn]
          exact (hmp.integrable_comp_emb (rotLIE g⁻¹).toHomeomorph.measurableEmbedding).mpr hb
        obtain ⟨h2, hz2⟩ := hew gC mE r0 g (by linarith)
        simp only [rotatedForce, rotatedDensity, add_smul]
        change (∫ x : Vec3, (rotatedDensity rhoA 0 g x • newtonField gC mE r0 x +
          rotatedDensity (zfS a0) 0 g x • newtonField gC mE r0 x)) = _
        rw [iaddV h1 h2, hz2, add_zero]; rfl
      have heg : ∀ g : SO3,
          effCenterOfGravity (fun x => rhoA x + zfS a0 x) gC mE r0 0 g =
            effCenterOfGravity rhoA gC mE r0 0 g := fun g => by
        simp only [effCenterOfGravity, htmA, hfg g]
      exact ⟨fun g => ⟨hfg g, heg g⟩, by simp only [avgCenterOfGravity, heg]⟩
    have hsuppK5 : ∀ x, 5 < ‖x - 0‖ → rhoK x = 0 := fun x hx => hsuppK x fun hm => by
        rw [mem_closedBall, dist_eq_norm] at hm; rw [sub_zero] at hx
        have := norm_add_le (x - a0) a0; rw [sub_add_cancel, ha0] at this; linarith
    have hint_ne : (interior K).Nonempty :=
      ⟨a0, mem_interior.mpr ⟨ball a0 4, ball_subset_closedBall, isOpen_ball,
        mem_ball_self (by norm_num)⟩⟩
    refine ⟨K, rhoK, convex_closedBall a0 4, kCB a0 4, hint_ne,
      hintK, hge1, hsuppK, htmK.symm ▸ hag, ?_, ?_⟩
    · intro r0 hdist; rw [hcmK] at hdist ⊢
      have hsupp05 : ∀ x, 5 < ‖x - 0‖ → rho0K x = 0 := fun x hx => hsupp0 x (by linarith only [hx])
      obtain ⟨_, hfa⟩ := haI rho0K 5 hint0 hsupp05 le_rfl
      obtain ⟨hfg, havg⟩ := hfa gConst mExt r0 hdist
      have h0p := hth6.1.2 r0 (by linarith only [hdist])
      have hwp := ((eff_cog_wellposed_force_avg_and_radial mu gConst mExt r0 hg hmE).2.1
        rhoK 0 5 hintK hnnK hsuppK5 (htmK.symm ▸ hag) (by norm_num) hdist).2.1
      exact ⟨fun g => ⟨(hwp g _).mpr rfl, (hfg g).2.trans (h0p.1 g)⟩, havg.trans h0p.2.1⟩
    · intro r rhop hr hrhop
      obtain ⟨rStar, ⟨hbq, hrs_cube, hrs_lam⟩, _⟩ := hth6.2.2.2 rhop hrhop
      have hgS : (4 + rStar) ^ 3 = 64 + 729 / (4 * rhop) := by
        have hc (a b : ℝ) (hb : b ≠ 0) : 9 * (324 * b) / (16 * b * a) = 729 / (4 * a) := by
          simp only [div_eq_mul_inv, mul_inv]
          trans (b * b⁻¹) * (729 * (4⁻¹ * a⁻¹))
          · ring
          · rw [mc0 hb, one_mul]
        rw [hrs_cube, htm0, show (4 : ℝ) ^ 3 = 64 by norm_num, hc rhop pi pi_ne_zero]
      let rhoG := paintDensity K r rhoK rhop; let rhoG0 := paintDensity K r rho0K rhop
      have hdm : rhoG = fun x => rhoG0 x + zfS a0 x := by
        funext x; dsimp only [rhoG, rhoG0, paintDensity, rhoK]
        by_cases hx : x ∈ K
        · simp only [indicator_of_mem hx]; ring
        · simp only [indicator_of_notMem hx,
            hsupp_sh x (lt_of_not_ge fun h => hx (by rwa [mem_closedBall, dist_eq_norm])), add_zero]
      have hpr := hth6.2.2.1 r rhop hr hrhop
      have hbt : paintBody K r = closedBall a0 (4 + r) := hpr.1
      have hpar0 := parallel_body_and_centroid_shift K rho0K r rhop (kCB a0 4)
        ⟨a0, mem_closedBall_self (by norm_num)⟩ hr hint0 hnn0
        (fun x hx => indicator_of_notMem (fun h => hx (hsub34 h)) _) hag hrhop
      have hintG0 : Integrable rhoG0 := hpar0.2.2.2.2.2.2.1
      have hsuppG0 : ∀ x, 5 + r < ‖x - 0‖ → rhoG0 x = 0 := fun x hx =>
        hpar0.2.2.2.2.2.2.2.2.1 x fun hm => by
          rw [hbt, mem_closedBall, dist_eq_norm] at hm; rw [sub_zero] at hx
          have := norm_add_le (x - a0) a0; rw [sub_add_cancel, ha0] at this; linarith
      obtain ⟨_, hfaG⟩ := haI rhoG0 (5 + r) hintG0 hsuppG0 (by linarith only [hr])
      have hec : ∀ r0 : Vec3, 5 + r < ‖(0 : Vec3) - r0‖ →
          radialShift rhoG 0 r0 mu = radialShift rhoG0 0 r0 mu := fun r0 hd => by
        simp only [radialShift, hdm, (hfaG 1 1 r0 hd).2]
      have ha1 : ‖a0 - (0 : Vec3)‖ = 1 := by rw [sub_zero, ha0]
      let mp := rhop * (4 / 3 * pi * ((4 + r) ^ 3 - 4 ^ 3)); let lam := mp / (totalMass rho0K + mp)
      let mpS := rhop * (4 / 3 * pi * ((4 + rStar) ^ 3 - 4 ^ 3))
      have haj : 0 < mp := mul_pos hrhop (mul_pos (by positivity)
        (sub_pos.mpr (pow_lt_pow_left₀ (lt_add_of_pos_right 4 hr) (n0 4) (by omega))))
      have hbB : 0 < mpS := mul_pos hrhop (mul_pos (by positivity)
        (sub_pos.mpr (pow_lt_pow_left₀ (lt_add_of_pos_right 4 hbq) (n0 4) (by omega))))
      have hbj : r < rStar → lam < 3 / 7 := fun hlt => by
        rw [← hrs_lam]; dsimp only [lam]
        have hmlt : mp < mpS := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (sub_lt_sub_right
            (pow_lt_pow_left₀ (add_lt_add_right hlt 4) (by linarith only [hr]) (by omega)) _)
          (by positivity)) hrhop
        change mp / (totalMass rho0K + mp) < mpS / (totalMass rho0K + mpS)
        rw [div_lt_div_iff₀ (add_pos hag haj) (add_pos hag hbB)]
        linarith [mul_lt_mul_of_pos_right hmlt hag]
      have hfp : rStar ≤ r → 3 / 7 ≤ lam := fun hle => by
        rw [← hrs_lam]; dsimp only [lam]
        have hmle : mpS ≤ mp := mll (mll (sub_le_sub_right
            (pl0 (by linarith only [hbq]) (add_le_add_right hle 4) 3) _)
          (by positivity)) hrhop.le
        change mpS / (totalMass rho0K + mpS) ≤ mp / (totalMass rho0K + mp)
        rw [div_le_div_iff₀ (add_pos hag hbB) (add_pos hag haj)]
        linarith [mlr hmle hag.le]
      have hcrit : r = rStar → ∀ e : Vec3, ‖e‖ = 1 → Tendsto
            (fun D : ℝ => (D ^ 5) • (avgCenterOfGravity rhoG gConst mExt
              (centerOfMass rhoK - D • e) (centerOfMass rhoK) mu - centerOfMass rhoK))
            atTop (nhds ((108 / 12005 : ℝ) • e)) := fun heqr e he => by
        have hl37 : lam = 3 / 7 := by dsimp only [lam, mp]; rw [heqr]; exact hrs_lam
        have h0c := hpr.2.2.2.2.2.1 hl37 e he; rw [ha1, one_pow, mul_one] at h0c; rw [hcmK]
        refine h0c.congr' (eventually_atTop.mpr ⟨5 + r + 1, fun D hD => ?_⟩)
        have hd : 5 + r < ‖(0 : Vec3) - (0 - D • e)‖ := by
          rw [sub_sub_cancel, norm_smul, he, mul_one, norm_eq_abs,
            abs_of_pos (by linarith only [hD, hr])]
          linarith only [hD]
        exact ((congr_arg (fun v => (D ^ 5) • (v - 0))
          (hdm.symm ▸ (hfaG gConst mExt (0 - D • e) hd).2))).symm
      obtain ⟨D0, hD0, hD0p⟩ := hpr.2.2.2.2.2.2; rw [ha1] at hD0
      have hparK := parallel_body_and_centroid_shift K rhoK r rhop (kCB a0 4)
        ⟨a0, mem_closedBall_self (by norm_num)⟩ hr hintK hnnK hsuppK
        (htmK.symm ▸ hag) hrhop
      have hsuppG : ∀ x, 5 + r < ‖x - 0‖ → rhoG x = 0 := fun x hx =>
        hparK.2.2.2.2.2.2.2.2.1 x fun hm => by
          rw [hbt, mem_closedBall, dist_eq_norm] at hm; rw [sub_zero] at hx
          have := norm_add_le (x - a0) a0; rw [sub_add_cancel, ha0] at this; linarith
      refine ⟨rStar, hbq, hgS, hcrit, D0, by linarith only [hD0, hr], fun r0 hD => ?_⟩
      rw [hcmK] at hD ⊢
      have hd5 : 5 + r < ‖(0 : Vec3) - r0‖ := by linarith only [hD0, hD, hr]
      obtain ⟨hne0, hneg0, hpos0⟩ := hD0p r0 hD; rw [hcm0] at hne0
      have hext : ∀ x ∈ paintBody K r, ‖x - 0‖ < ‖r0 - 0‖ := fun x hx => by
        rw [hbt, mem_closedBall, dist_eq_norm] at hx
        have h1 : ‖x‖ ≤ 5 + r := by
          have := norm_add_le (x - a0) a0; rw [sub_add_cancel, ha0] at this; linarith
        rw [sub_zero, sub_zero]; rw [zero_sub, norm_neg] at hd5; exact h1.trans_lt hd5
      have hwpG := ((eff_cog_wellposed_force_avg_and_radial mu gConst mExt r0 hg hmE).2.1
        rhoG 0 (5 + r) hparK.2.2.2.2.2.2.1 hparK.2.2.2.2.2.2.2.1 hsuppG
        (by rw [hparK.2.2.2.2.2.2.2.2.2.1, htmK]
            exact add_pos hag (mul_pos hrhop hparK.2.2.2.2.2.1))
        (by linarith only [hr]) hd5).2.1
      have hfo : avgCenterOfGravity rhoG gConst mExt r0 0 mu =
          avgCenterOfGravity rhoG0 gConst mExt r0 0 mu := by
        rw [hdm]; exact (hfaG gConst mExt r0 hd5).2
      exact ⟨hext, fun g => (hwpG g _).mpr rfl, hfo.symm ▸ hne0,
        fun hlt => (hec r0 hd5).symm ▸ hneg0 (hbj hlt),
        fun hle => (hec r0 hd5).symm ▸ hpos0 (hfp hle)⟩
  · have hth7 := uniform_painted_hemisphere_and_steiner_limit mu rho0 gConst mExt hrho0 hg hmE
    obtain ⟨D0, hD0, hD0p⟩ := (hth7.2.2.1 r hr).2.2.2.2.2
    exact ⟨hth7.1.1, hth7.1.2.1, hth7.1.2.2.1,
      fun x hx => indicator_of_mem hx _, fun x hx => indicator_of_notMem hx _,
      D0, hD0, fun r0 hD => ⟨(hD0p r0 hD).1, (hD0p r0 hD).2.1, (hD0p r0 hD).2.2.1⟩⟩
end

end Mathoverflow516065

end
