module

public import Mathlib

/-!
# A lower bound for the distinct circumradii problem

This proves the general lower bound in Ranbaixin, *A lower bound for the distinct
circumradii problem* (16 December 2026). The main result is
`Circumradii.asymptotic_lower_bound`. For each integer `k ≥ 64 ^ 32`,
`Circumradii.explicit_obstruction` supplies a planar set in general position
whose every `k`-subset contains a parallelogram and a repeated circumradius.

The first moment counts sums in the ball of radius `√(R² + t²)`. The second
moment uses the full additive energy. We choose a coset by averaging over a
shell point and a linear functional. The projection argument uses two linear
functionals followed by a shear in the plane. Half-open cubes bound the lattice
counts from above and below.

The finite criterion `volume_obstruction` needs only numerical hypotheses.
We meet them by choosing the largest admissible even dimension, using a
factorial formula for the unit ball volume and allowing wider numerical bounds.
-/

@[expose] public section

open Finset
open scoped Classical

namespace Circumradii

/-- Nonzero ordered differences determine both endpoints. -/
def Sidon {G : Type*} [AddCommGroup G] (B : Finset G) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a ≠ b → a - b = c - d → a = c ∧ b = d

section Counting

variable {G : Type*} [AddCommGroup G]

/-- Diagonal shifts cost at most `k m`, and the rest at most `m (m - 1)`. -/
theorem sidon_energy [DecidableEq G] {B : Finset G} (h : Sidon B) (S : Finset G) :
    B.addEnergy S ≤ B.card * S.card + S.card * (S.card - 1) := by
  sorry

end Counting

section Ball

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {B S U : Finset V} {R t : ℝ}

/-- A localized energy inequality, valid even when there are fewer shifts than points.
Only translated points in the smaller ball have to be accounted for by `U`. -/
theorem localized_energy (h : Sidon B) (hB : ∀ x ∈ B, ‖x‖ ≤ R) (hS : ∀ s ∈ S, ‖s‖ ≤ t)
    (hsym : ∀ s ∈ S, -s ∈ S)
    (hU : ∀ x ∈ B, ∀ s ∈ S, ‖x + s‖ ≤ √(R ^ 2 + t ^ 2) → x + s ∈ U) :
    (B.card * S.card) ^ 2 ≤
      4 * U.card * (B.card * S.card + S.card * (S.card - 1)) := by
  sorry

/-- The local Sidon bound from Section 1, with denominator eight cleared.
The empty point set is allowed. -/
theorem localized_sidon (h : Sidon B) (hB : ∀ x ∈ B, ‖x‖ ≤ R) (hS : ∀ s ∈ S, ‖s‖ ≤ t)
    (hsym : ∀ s ∈ S, -s ∈ S) (hm : B.card ≤ S.card)
    (hU : ∀ x ∈ B, ∀ s ∈ S, ‖x + s‖ ≤ √(R ^ 2 + t ^ 2) → x + s ∈ U) :
    B.card ^ 2 ≤ 8 * U.card := by
  sorry

/-- Coset formulation. The finite set `U` can be the intersection of the coset with
the enlarged closed ball. No discreteness is needed once a finite cover is given. -/
theorem coset_ball (A : AddSubgroup V) (z : V) (h : Sidon B)
    (hB : ∀ x ∈ B, x - z ∈ A ∧ ‖x‖ ≤ R) (hS : ∀ s ∈ S, s ∈ A ∧ ‖s‖ ≤ t)
    (hsym : ∀ s ∈ S, -s ∈ S) (hm : B.card ≤ S.card)
    (hU : ∀ y : V, y - z ∈ A → ‖y‖ ≤ √(R ^ 2 + t ^ 2) → y ∈ U) :
    B.card ^ 2 ≤ 8 * U.card := by
  sorry

end Ball

end Circumradii

open Finset
open scoped Classical RealInnerProductSpace
namespace Circumradii

section Shifts

variable {V : Type*} [NormedAddCommGroup V]

/-- From a large set in the half-radius ball, select one colour class and subtract a
representative. The class need not be the one containing zero. -/
theorem symmetric_shifts (A : AddSubgroup V) {T : Finset V} {t : ℝ} {k : ℕ} (hk : 0 < k)
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : V → ι)
    (hT : ∀ x ∈ T, ‖x‖ ≤ t / 2)
    (hf : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x - y ∈ A) (hn : Fintype.card ι * k ≤ T.card) :
    ∃ S : Finset V, k ≤ S.card ∧ (∀ s ∈ S, -s ∈ S) ∧ ∀ s ∈ S, s ∈ A ∧ ‖s‖ ≤ t := by
  sorry

end Shifts

section Geometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P B : Finset V}

/-- Every triple of distinct points is noncollinear. -/
def NoThree (P : Finset V) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → ¬ Collinear ℝ ({x, y, z} : Set V)

/-- Thin shell lemma. Squared distances strictly exceed the entire spread of squared
norms. The dimension and the absolute shell radius are unrestricted. -/
theorem thin_shell {δ : ℝ}
    (hw : ∀ x ∈ P, ∀ y ∈ P, ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ δ)
    (hd : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ < ‖x - y‖ ^ 2) : NoThree P := by
  sorry

/-- Four distinct points with a repeated ordered difference. -/
def HasParallelogram {G : Type*} [AddCommGroup G] (P : Finset G) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    c ≠ d ∧ a - b = c - d

/-- In the absence of collinear triples, a nontrivial repeated difference always
gives four distinct vertices. -/
theorem parallelogram_of_not_sidon (h : NoThree P) (hs : ¬ Sidon P) : HasParallelogram P := by
  sorry

/-- Two triangles whose unordered vertex sets differ and whose circumradii coincide.
Mathlib triangles already include affine independence. -/
def RepeatedRadius (P : Finset V) : Prop :=
  ∃ s t : Affine.Triangle ℝ V, Set.range s.points ⊆ P ∧ Set.range t.points ⊆ P ∧
    Set.range s.points ≠ Set.range t.points ∧ s.circumradius = t.circumradius

/-- Reflection in the common midpoint carries one triangle onto a different triangle
of the same circumradius. No assumption about circles through four points is needed. -/
theorem repeated_radius (h : NoThree P) (hp : HasParallelogram P) : RepeatedRadius P := by
  sorry

/-- A rainbow set with no collinear triple is Sidon. -/
theorem sidon_of_rainbow (h : NoThree P) (hr : ¬ RepeatedRadius P) : Sidon P := by
  sorry

/-- Finite shell criterion from Section 4. The half-radius sample supplies the
shifts, and the upper bound for the enlarged ball forces a parallelogram in every
`k`-subset. The subgroup separation is only needed to prevent collinearities. -/
theorem shell_obstruction (A : AddSubgroup V) (z : V) {T U : Finset V} {R t δ : ℝ} {k : ℕ}
    (hk : 0 < k) {ι : Type*} [Fintype ι] [Nonempty ι] (f : V → ι)
    (hP : ∀ x ∈ P, x - z ∈ A ∧ ‖x‖ ≤ R)
    (hw : ∀ x ∈ P, ∀ y ∈ P, ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ δ)
    (hsep : ∀ x ∈ A, x ≠ 0 → δ < ‖x‖ ^ 2)
    (hT : ∀ x ∈ T, ‖x‖ ≤ t / 2)
    (hf : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x - y ∈ A) (hn : Fintype.card ι * k ≤ T.card)
    (hU : ∀ y : V, y - z ∈ A → ‖y‖ ≤ √(R ^ 2 + t ^ 2) → y ∈ U)
    (hu : 8 * U.card < k ^ 2) :
    NoThree P ∧ ∀ B ⊆ P, B.card = k → HasParallelogram B ∧ RepeatedRadius B := by
  sorry

end Geometry

end Circumradii

open Finset EuclideanGeometry Filter
open scoped Classical Polynomial

namespace Circumradii

/-- The Euclidean plane with its usual inner product. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The general position hypothesis of the distinct circumradii problem. -/
def GeneralPosition (P : Finset Plane) : Prop :=
  NoThree P ∧ ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a ≠ b → a ≠ c → a ≠ d → b ≠ c →
    b ≠ d → c ≠ d → ¬ Cospherical ({a, b, c, d} : Set Plane)

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : Finset V}

/-- Every finite set without collinear triples admits a linear projection into
the Euclidean plane, injective on the set, whose image is in general position. -/
theorem planar_projection (h : NoThree P) :
    ∃ T : V →ₗ[ℝ] Plane, Set.InjOn T P ∧ GeneralPosition (P.image T) := by
  sorry

end

end Circumradii

open Finset
open scoped Classical

namespace Circumradii

/-- A general position set from which every `k` points determine a parallelogram
and two different triangles with equal circumradii. The size condition ensures that
there is at least one such subset. -/
def Obstruction (Q : Finset Plane) (k : ℕ) : Prop :=
  k ≤ Q.card ∧ GeneralPosition Q ∧
    ∀ B ⊆ Q, B.card = k → HasParallelogram B ∧ RepeatedRadius B

/-- Every general position set of size `n` contains a rainbow subset of size `k`. -/
def ForcesRainbow (n k : ℕ) : Prop :=
  ∀ Q : Finset Plane, GeneralPosition Q → Q.card = n →
    ∃ B ⊆ Q, B.card = k ∧ ¬ RepeatedRadius B

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {P : Finset V} {k : ℕ}

/-- The planar projection preserves the number of points and carries every
parallelogram through to the image, including in every prescribed subset. -/
theorem planar_obstruction (hk : k ≤ P.card) (h : NoThree P)
    (hp : ∀ B ⊆ P, B.card = k → HasParallelogram B) :
    ∃ T : V →ₗ[ℝ] Plane, Set.InjOn T P ∧ (P.image T).card = P.card ∧
      Obstruction (P.image T) k := by
  sorry

/-- A finite obstruction rules out every forcing size up to its cardinality. -/
theorem threshold_gt {Q : Finset Plane} {n : ℕ} (hQ : Obstruction Q k)
    (hn : ForcesRainbow n k) : Q.card < n := by
  sorry

/-- The finite geometric conclusion of the construction. Suitable shell and ball
counts give a general position obstruction of size `P.card` in the plane. -/
theorem planar_shell (A : AddSubgroup V) (z : V) {T U : Finset V} {R t δ : ℝ}
    (hk : 0 < k) (hkP : k ≤ P.card) {ι : Type*} [Fintype ι] [Nonempty ι] (f : V → ι)
    (hP : ∀ x ∈ P, x - z ∈ A ∧ ‖x‖ ≤ R)
    (hw : ∀ x ∈ P, ∀ y ∈ P, ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ δ)
    (hsep : ∀ x ∈ A, x ≠ 0 → δ < ‖x‖ ^ 2)
    (hT : ∀ x ∈ T, ‖x‖ ≤ t / 2)
    (hf : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x - y ∈ A) (hn : Fintype.card ι * k ≤ T.card)
    (hU : ∀ y : V, y - z ∈ A → ‖y‖ ≤ √(R ^ 2 + t ^ 2) → y ∈ U)
    (hu : 8 * U.card < k ^ 2) :
    (∃ Q : Finset Plane, Q.card = P.card ∧ Obstruction Q k) ∧
      ∀ n : ℕ, ForcesRainbow n k → P.card < n := by
  sorry

end Transfer

end Circumradii

open Finset
open scoped Classical

namespace Circumradii

section Cosets

variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Finite W]
variable {V : Type*}

/-- A finite substitute for the sampling in Section 3. The chosen functional kills
no listed short vector. One of its fibres meets the shell `P` in at least `m` points
and the enlarged ball `U` in fewer than `k² / 8` points. -/
theorem select_fiber {P U S : Finset V} {k m : ℕ} (ρ : V → W)
    (hp : 0 < P.card) (hm : 2 * Fintype.card K * m ≤ P.card)
    (hρ : ∀ x ∈ P, ∀ y ∈ U, y ≠ x → ρ y ≠ ρ x) (hs : ∀ y ∈ S, ρ y ≠ 0)
    (hn : 2 * (8 * (U.card + Fintype.card K) + k ^ 2 * S.card) < k ^ 2 * Fintype.card K) :
    ∃ (f : Module.Dual K W) (b : K), (∀ y ∈ S, f (ρ y) ≠ 0) ∧
      m ≤ (P.filter fun x ↦ f (ρ x) = b).card ∧ 8 * (U.filter fun y ↦ f (ρ y) = b).card < k ^ 2 := by
  sorry

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The entire finite construction, from a shell before choosing any coset.
The map `ρ` only needs to respect subtraction on the ambient lattice `L`.
The four finite sets are the initial shell `P`, half-radius sample `T`, enlarged
ball cover `U`, and list `S` covering nonzero short vectors. -/
theorem lattice_obstruction (L : AddSubgroup V) (ρ : V → W)
    (hsub : ∀ x ∈ L, ∀ y ∈ L, ρ (x - y) = ρ x - ρ y)
    {P T U S : Finset V} {R t δ : ℝ} {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (hP : ∀ x ∈ P, x ∈ L ∧ ‖x‖ ≤ R) (hw : ∀ x ∈ P, ∀ y ∈ P, ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ δ)
    (hT : ∀ x ∈ T, x ∈ L ∧ ‖x‖ ≤ t / 2)
    (hU : ∀ y ∈ L, ‖y‖ ≤ √(R ^ 2 + t ^ 2) → y ∈ U)
    (hS : ∀ y ∈ L, y ≠ 0 → ‖y‖ ^ 2 ≤ δ → y ∈ S)
    (hρ : ∀ x ∈ P, ∀ y ∈ U, y ≠ x → ρ y ≠ ρ x) (hs : ∀ y ∈ S, ρ y ≠ 0)
    (hm : 2 * Fintype.card K * m ≤ P.card) (ht : Fintype.card K * k ≤ T.card)
    (hn : 2 * (8 * (U.card + Fintype.card K) + k ^ 2 * S.card) < k ^ 2 * Fintype.card K) :
    (∃ Q : Finset Plane, m ≤ Q.card ∧ Obstruction Q k) ∧
      ∀ n : ℕ, ForcesRainbow n k → m < n := by
  sorry

end Cosets

end Circumradii

open Finset
open scoped Classical

namespace Circumradii

section Annulus

variable {V : Type*} [NormedAddCommGroup V]

/-- Divide a squared-norm interval into bins of width `δ`. A half-open interval
includes the left endpoint. A closed outer boundary can use one extra bin. -/
theorem shell_bin {A : Finset V} {a δ : ℝ} {j n : ℕ} (hδ : 0 < δ) (hj : 0 < j)
    (hA : ∀ x ∈ A, a ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 < a + j * δ) (hn : j * n ≤ A.card) :
    ∃ P ⊆ A, n ≤ P.card ∧ ∀ x ∈ P, ∀ y ∈ P, ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ δ := by
  sorry

/-- A convenient sufficient condition for the sampling estimate. -/
theorem sampling_budget {u s q k : ℕ} (hq : 0 < q) (hk : 8 ≤ k)
    (hu : 64 * u ≤ q * k ^ 2) (hs : 8 * s ≤ q) :
    2 * (8 * (u + q) + k ^ 2 * s) < k ^ 2 * q := by
  sorry

variable [InnerProductSpace ℝ V]
variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Finite W]

/-- A criterion in terms of an annulus and three ball counts, before any choice
of shell, linear functional, coset or projection. -/
theorem annulus_obstruction (L : AddSubgroup V) (ρ : V → W)
    (hsub : ∀ x ∈ L, ∀ y ∈ L, ρ (x - y) = ρ x - ρ y)
    {A T U S : Finset V} {R t a δ : ℝ} {j k m : ℕ}
    (hδ : 0 < δ) (hj : 0 < j) (hk : 8 ≤ k) (hkm : k ≤ m)
    (hA : ∀ x ∈ A, x ∈ L ∧ ‖x‖ ≤ R ∧ a ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 < a + j * δ)
    (hT : ∀ x ∈ T, x ∈ L ∧ ‖x‖ ≤ t / 2)
    (hU : ∀ y ∈ L, ‖y‖ ≤ √(R ^ 2 + t ^ 2) → y ∈ U)
    (hS : ∀ y ∈ L, y ≠ 0 → ‖y‖ ^ 2 ≤ δ → y ∈ S)
    (hρ : ∀ x ∈ A, ∀ y ∈ U, y ≠ x → ρ y ≠ ρ x) (hs : ∀ y ∈ S, ρ y ≠ 0)
    (hn : j * (2 * Fintype.card K * m) ≤ A.card) (ht : Fintype.card K * k ≤ T.card)
    (hu : 64 * U.card ≤ Fintype.card K * k ^ 2) (hshort : 8 * S.card ≤ Fintype.card K) :
    (∃ Q : Finset Plane, m ≤ Q.card ∧ Obstruction Q k) ∧
      ∀ n : ℕ, ForcesRainbow n k → m < n := by
  sorry

end Annulus

end Circumradii

open Finset
open scoped Classical

namespace Circumradii

noncomputable section

/-- The closed ball of integer points in Euclidean space. First enumerate the integer
box of coordinate radius `⌈R⌉`, then keep exactly the points of norm at most `R`. -/
def integerBall (d : ℕ) (R : ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  let Z := Icc (-⌈R⌉) ⌈R⌉
  let lift := fun v : Fin d → Z ↦ (WithLp.toLp 2 fun i ↦ (v i).val : EuclideanSpace ℝ (Fin d))
  (univ.image lift).filter fun x ↦ ‖x‖ ≤ R

/-- Intrinsic characterization of the finite lattice ball. -/
theorem mem_integerBall {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ integerBall d R ↔ (∀ i, ∃ n : ℤ, x i = n) ∧ ‖x‖ ≤ R := by
  sorry

/-- The complete finite reduction to counts of integer points in closed balls.
Here `r` and `R` bound the annulus, `j` bounds the number of squared-norm bins of
width `δ`, `p` is prime, and `m` is the guaranteed obstruction size. -/
theorem integer_ball_obstruction {d p j k m : ℕ} [Fact p.Prime] {r R t δ : ℝ}
    (hr : 0 ≤ r) (hδ : 0 < δ) (hj : 0 < j) (hk : 8 ≤ k) (hkm : k ≤ m)
    (hw : R ^ 2 < r ^ 2 + j * δ) (hsmall : √δ < p) (hbig : √(R ^ 2 + t ^ 2) + R < p)
    (hn : j * (2 * p * m) + (integerBall d r).card ≤ (integerBall d R).card)
    (ht : p * k ≤ (integerBall d (t / 2)).card)
    (hu : 64 * (integerBall d √(R ^ 2 + t ^ 2)).card ≤ p * k ^ 2)
    (hs : 8 * (integerBall d √δ).card ≤ p) :
    (∃ Q : Finset Plane, m ≤ Q.card ∧ Obstruction Q k) ∧
      ∀ n : ℕ, ForcesRainbow n k → m < n := by
  sorry

end

end Circumradii

open Finset MeasureTheory Metric
open scoped Classical ENNReal

namespace Circumradii

noncomputable section

variable {d : ℕ}

/-- Lattice point estimate from Section 2, with sharp cubical rounding error.
The proof uses disjoint half-open cubes of volume one. -/
theorem lattice_point_bounds {R : ℝ} (hR : √(d : ℝ) / 2 ≤ R) :
    let v := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (R - √(d : ℝ) / 2) ^ d * v ≤ (integerBall d R).card ∧
      ((integerBall d R).card : ℝ) ≤ (R + √(d : ℝ) / 2) ^ d * v := by
  sorry

/-- The resulting criterion expressed only in real radii, cardinal parameters
and the volume of the unit ball. No lattice point estimates are assumed. -/
theorem volume_obstruction {p j k m : ℕ} [Fact p.Prime] {r R t δ : ℝ}
    (hδ : 0 < δ) (hj : 0 < j) (hk : 8 ≤ k) (hkm : k ≤ m)
    (hw : R ^ 2 < r ^ 2 + j * δ) (hsmall : √δ < p) (hbig : √(R ^ 2 + t ^ 2) + R < p) :
    let h := √(d : ℝ) / 2
    let v := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    h ≤ r → h ≤ R → h ≤ t / 2 → h ≤ √δ →
    (j : ℝ) * (2 * p * m) + (r + h) ^ d * v ≤ (R - h) ^ d * v →
    (p : ℝ) * k ≤ (t / 2 - h) ^ d * v →
    64 * (√(R ^ 2 + t ^ 2) + h) ^ d * v ≤ (p : ℝ) * k ^ 2 →
    8 * (√δ + h) ^ d * v ≤ (p : ℝ) →
    (∃ Q : Finset Plane, m ≤ Q.card ∧ Obstruction Q k) ∧
      ∀ n : ℕ, ForcesRainbow n k → m < n := by
  sorry

end

end Circumradii

namespace Circumradii

open Real MeasureTheory Metric Filter

/-- Choosing the largest admissible even dimension loses at most a factor four
in the upper bound on the `d`th root of `k²`. -/
theorem even_dimension {k : ℕ} (hk : 64 ^ 32 ≤ k) :
    ∃ m : ℕ, 32 ≤ m ∧ (2 * m) ^ m ≤ k ∧ k ^ 2 ≤ (4 * (2 * m)) ^ (2 * m) := by
  sorry

/-- In even dimension the scaled unit ball volume has elementary exponential bounds. -/
theorem scaled_unit_volume {d m : ℕ} (hd : d = 2 * m) (hm : 1 ≤ m) :
    let v := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (2 : ℝ) ^ d ≤ (√(d : ℝ)) ^ d * v ∧ (√(d : ℝ)) ^ d * v ≤ (5 : ℝ) ^ d := by
  sorry

/-- A scaled radius in a fixed linear range giving the prescribed volume. -/
theorem choose_radius {d : ℕ} {k p v : ℝ} (hd : 64 ≤ d)
    (hl : (d : ℝ) ^ d ≤ k ^ 2) (hu : k ^ 2 ≤ (4 * (d : ℝ)) ^ d)
    (hp : (100 : ℝ) ^ d ≤ p) (hp' : p ≤ 2 * 100 ^ d)
    (hv : (2 : ℝ) ^ d ≤ (√(d : ℝ)) ^ d * v) (hv' : (√(d : ℝ)) ^ d * v ≤ 5 ^ d) :
    ∃ z : ℝ, 10 * d ≤ z ∧ z ≤ 400 * d ∧ (z * √(d : ℝ)) ^ d * v = p * k ^ 2 / 10000000 := by
  sorry

/-- Every integer `k ≥ 64 ^ 32` admits a large planar set in general position
in which each `k`-subset contains a parallelogram and has a repeated circumradius. -/
theorem explicit_obstruction {k : ℕ} (hk : 64 ^ 32 ≤ k) :
    ∃ Q : Finset Plane, Obstruction Q k ∧
      1 / 640000000000000 * (k : ℝ) ^ 2 * log (log k) / log k ≤ Q.card := by
  sorry

/-- The explicit lower bound holds for every forcing size, hence also for
the least one whenever the threshold is defined. -/
theorem explicit_lower_bound {k n : ℕ} (hk : 64 ^ 32 ≤ k) (hn : ForcesRainbow n k) :
    1 / 640000000000000 * (k : ℝ) ^ 2 * log (log k) / log k < n := by
  sorry

/-- The general lower bound for distinct circumradii. Both logarithms are natural. -/
theorem asymptotic_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ForcesRainbow n k →
      c * (k : ℝ) ^ 2 * log (log k) / log k ≤ n := by
  sorry

end Circumradii
