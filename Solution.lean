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

/-- An ordered pair of unequal shifts determines at most one collision. -/
private lemma same_collision {B : Finset G} (h : Sidon B) {x y : (G × G) × G × G}
    (hx : x.1 ∈ B ×ˢ B) (hy : y.1 ∈ B ×ˢ B)
    (ex : x.1.1 + x.2.1 = x.1.2 + x.2.2) (ey : y.1.1 + y.2.1 = y.1.2 + y.2.2)
    (hne : x.2.1 ≠ x.2.2) (he : x.2 = y.2) : x = y :=
  have aux {a b u v : G} (e : a + u = b + v) : a - b = v - u :=
    sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm b v))
  have hn : x.1.1 ≠ x.1.2 := fun ab ↦
    hne (add_left_cancel ((congrArg (· + x.2.1) ab.symm).trans ex))
  have e : x.1.1 - x.1.2 = y.1.1 - y.1.2 :=
    (aux ex).trans ((congrArg (fun z : G × G ↦ z.2 - z.1) he).trans (aux ey).symm)
  have hp := h _ (mem_product.mp hx).1 _ (mem_product.mp hx).2
    _ (mem_product.mp hy).1 _ (mem_product.mp hy).2 hn e
  Prod.ext (Prod.ext hp.1 hp.2) he

/-- Diagonal shifts cost at most `k m`, and the rest at most `m (m - 1)`. -/
theorem sidon_energy [DecidableEq G] {B : Finset G} (h : Sidon B) (S : Finset G) :
    B.addEnergy S ≤ B.card * S.card + S.card * (S.card - 1) :=
  let C := ((B ×ˢ B) ×ˢ S ×ˢ S).filter fun z ↦ z.1.1 + z.2.1 = z.1.2 + z.2.2
  let D := fun z : (G × G) × G × G ↦ z.2.1 = z.2.2
  have hd : (C.filter D).card ≤ (B ×ˢ S).card :=
    let π := fun z : (G × G) × G × G ↦ (z.1.1, z.2.1)
    let ι := fun z : G × G ↦ ((z.1, z.1), z.2, z.2)
    have inv : ∀ z ∈ C.filter D, ι (π z) = z := fun z hz ↦
      have hst : z.2.1 = z.2.2 := (mem_filter.mp hz).2
      have he : z.1.1 + z.2.1 = z.1.2 + z.2.2 := (mem_filter.mp (mem_filter.mp hz).1).2
      have hab := add_right_cancel (he.trans (congrArg (z.1.2 + ·) hst.symm))
      Prod.ext (Prod.ext rfl hab) (Prod.ext rfl hst)
    card_le_card_of_injOn π
      (fun z hz ↦
        have hp := mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1
        mem_product.mpr ⟨(mem_product.mp hp.1).1, (mem_product.mp hp.2).1⟩)
      (fun x hx y hy he ↦ (inv x hx).symm.trans ((congrArg ι he).trans (inv y hy)))
  have ho : (C.filter fun z ↦ ¬ D z).card ≤ S.offDiag.card :=
    card_le_card_of_injOn Prod.snd
      (fun z hz ↦
        have hp := mem_product.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
        mem_offDiag.mpr ⟨hp.1, hp.2, (mem_filter.mp hz).2⟩)
      (fun _ hx _ hy he ↦
        have px := mem_filter.mp (mem_filter.mp hx).1
        have py := mem_filter.mp (mem_filter.mp hy).1
        same_collision h (mem_product.mp px.1).1 (mem_product.mp py.1).1 px.2 py.2
          (mem_filter.mp hx).2 he)
  calc
    B.addEnergy S = C.card := rfl
    _ = _ := (card_filter_add_card_filter_not D).symm
    _ ≤ (B ×ˢ S).card + S.offDiag.card := Nat.add_le_add hd ho
    _ = _ := by rw [card_product, offDiag_card, Nat.mul_sub, Nat.mul_one]

end Counting

section Ball

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {B S U : Finset V} {R t : ℝ}

/-- A failed shift can be reversed. The parallelogram law keeps the radius at
`√(R² + t²)`, including at the boundary. -/
private lemma reverse_shift {x s : V} (hx : ‖x‖ ≤ R) (hs : ‖s‖ ≤ t)
    (h : ¬ ‖x + s‖ ≤ √(R ^ 2 + t ^ 2)) : ‖x + -s‖ ≤ √(R ^ 2 + t ^ 2) :=
  have hb := (sq_le_sq₀ (norm_nonneg x) ((norm_nonneg x).trans hx)).mpr hx
  have ht := (sq_le_sq₀ (norm_nonneg s) ((norm_nonneg s).trans hs)).mpr hs
  have hf : R ^ 2 + t ^ 2 < ‖x + s‖ ^ 2 :=
    lt_of_not_ge fun hle ↦ h (Real.le_sqrt_of_sq_le hle)
  have h' : ‖x - s‖ ^ 2 ≤ R ^ 2 + t ^ 2 := by
    linarith only [parallelogram_law_with_norm ℝ x s, hb, ht, hf]
  sub_eq_add_neg x s ▸ Real.le_sqrt_of_sq_le h'

/-- At least half of all representations have sum in `U`. -/
private lemma half_inside [DecidableEq V] (hB : ∀ x ∈ B, ‖x‖ ≤ R) (hS : ∀ s ∈ S, ‖s‖ ≤ t)
    (hsym : ∀ s ∈ S, -s ∈ S)
    (hU : ∀ x ∈ B, ∀ s ∈ S, ‖x + s‖ ≤ √(R ^ 2 + t ^ 2) → x + s ∈ U) :
    B.card * S.card ≤ 2 * ((B ×ˢ S).filter fun z ↦ z.1 + z.2 ∈ U).card :=
  let P := fun z : V × V ↦ z.1 + z.2 ∈ U
  let T := B ×ˢ S
  have hin : (T.filter fun z ↦ ¬ P z).card ≤ (T.filter P).card :=
    card_le_card_of_injOn (fun z ↦ (z.1, -z.2))
      (fun _ hz ↦
        have ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hz).1
        have hs := hsym _ hb
        mem_filter.mpr ⟨mem_product.mpr ⟨ha, hs⟩, hU _ ha _ hs
          (reverse_shift (hB _ ha) (hS _ hb) fun e ↦ (mem_filter.mp hz).2 (hU _ ha _ hb e))⟩)
      (fun _ _ _ _ he ↦ Prod.ext (Prod.mk.inj he).1 (neg_injective (Prod.mk.inj he).2))
  calc
    B.card * S.card = T.card := (card_product B S).symm
    _ = _ := (card_filter_add_card_filter_not P).symm
    _ ≤ (T.filter P).card + (T.filter P).card := Nat.add_le_add_left hin _
    _ = _ := (two_mul _).symm

/-- A localized energy inequality, valid even when there are fewer shifts than points.
Only translated points in the smaller ball have to be accounted for by `U`. -/
theorem localized_energy (h : Sidon B) (hB : ∀ x ∈ B, ‖x‖ ≤ R) (hS : ∀ s ∈ S, ‖s‖ ≤ t)
    (hsym : ∀ s ∈ S, -s ∈ S)
    (hU : ∀ x ∈ B, ∀ s ∈ S, ‖x + s‖ ≤ √(R ^ 2 + t ^ 2) → x + s ∈ U) :
    (B.card * S.card) ^ 2 ≤
      4 * U.card * (B.card * S.card + S.card * (S.card - 1)) :=
  let n := ((B ×ˢ S).filter fun z ↦ z.1 + z.2 ∈ U).card
  calc
    (B.card * S.card) ^ 2 ≤ (2 * n) ^ 2 :=
      Nat.pow_le_pow_left (half_inside hB hS hsym hU) _
    _ = 4 * n ^ 2 := mul_pow 2 n 2
    _ ≤ 4 * (U.card * B.addEnergy S) :=
      Nat.mul_le_mul_left 4 (card_sq_le_card_mul_addEnergy B S U)
    _ ≤ 4 * (U.card * (B.card * S.card + S.card * (S.card - 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sidon_energy h S))
    _ = _ := (mul_assoc _ _ _).symm

/-- The local Sidon bound from Section 1, with denominator eight cleared.
The empty point set is allowed. -/
theorem localized_sidon (h : Sidon B) (hB : ∀ x ∈ B, ‖x‖ ≤ R) (hS : ∀ s ∈ S, ‖s‖ ≤ t)
    (hsym : ∀ s ∈ S, -s ∈ S) (hm : B.card ≤ S.card)
    (hU : ∀ x ∈ B, ∀ s ∈ S, ‖x + s‖ ≤ √(R ^ 2 + t ^ 2) → x + s ∈ U) :
    B.card ^ 2 ≤ 8 * U.card :=
  if hp : 0 < S.card then
    have h2 : B.card * S.card + S.card * (S.card - 1) ≤ 2 * S.card ^ 2 :=
      (Nat.add_le_add (Nat.mul_le_mul_right S.card hm)
        (Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1))).trans_eq
        (by rw [two_mul, sq])
    Nat.le_of_mul_le_mul_right
      (calc
        B.card ^ 2 * S.card ^ 2 = (B.card * S.card) ^ 2 := (mul_pow _ _ _).symm
        _ ≤ _ := localized_energy h hB hS hsym hU
        _ ≤ 4 * U.card * (2 * S.card ^ 2) := Nat.mul_le_mul_left _ h2
        _ = 8 * U.card * S.card ^ 2 := by ring)
      (pow_pos hp _)
  else
    have he : B.card = 0 := Nat.eq_zero_of_le_zero (hm.trans (le_of_not_gt hp))
    by simp [he]

/-- Coset formulation. The finite set `U` can be the intersection of the coset with
the enlarged closed ball. No discreteness is needed once a finite cover is given. -/
theorem coset_ball (A : AddSubgroup V) (z : V) (h : Sidon B)
    (hB : ∀ x ∈ B, x - z ∈ A ∧ ‖x‖ ≤ R) (hS : ∀ s ∈ S, s ∈ A ∧ ‖s‖ ≤ t)
    (hsym : ∀ s ∈ S, -s ∈ S) (hm : B.card ≤ S.card)
    (hU : ∀ y : V, y - z ∈ A → ‖y‖ ≤ √(R ^ 2 + t ^ 2) → y ∈ U) :
    B.card ^ 2 ≤ 8 * U.card :=
  localized_sidon h (fun _ hx ↦ (hB _ hx).2) (fun _ hs ↦ (hS _ hs).2) hsym hm
    (fun x hx s hs ↦ hU _ ((sub_add_eq_add_sub x z s) ▸ A.add_mem (hB _ hx).1 (hS _ hs).1))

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
    ∃ S : Finset V, k ≤ S.card ∧ (∀ s ∈ S, -s ∈ S) ∧ ∀ s ∈ S, s ∈ A ∧ ‖s‖ ≤ t :=
  let ⟨i, _, hi⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := T) (fun x _ ↦ mem_univ (f x)) univ_nonempty hn
  let Q := T.filter fun x ↦ f x = i
  let ⟨y, hy⟩ := card_pos.mp (hk.trans_le hi)
  let H := Q.image fun x ↦ x - y
  let S := H ∪ H.image Neg.neg
  have hc : k ≤ H.card := hi.trans_eq (card_image_of_injOn
    (show Set.InjOn (fun x ↦ x - y) Q from fun _ _ _ _ e ↦ sub_left_inj.mp e)).symm
  have hH : ∀ x ∈ H, x ∈ A ∧ ‖x‖ ≤ t := fun _ hx ↦
    let ⟨x, hx', ex⟩ := mem_image.mp hx
    have ⟨ax, fx⟩ := mem_filter.mp hx'
    have ⟨ay, fy⟩ := mem_filter.mp hy
    have hr : ‖x - y‖ ≤ t :=
      (norm_sub_le x y).trans ((add_le_add (hT x ax) (hT y ay)).trans_eq (add_halves t))
    ex ▸ And.intro (hf x ax y ay (fx.trans fy.symm)) hr
  have neg : ∀ x ∈ S, -x ∈ S := fun x hx ↦
    (mem_union.mp hx).elim (fun h ↦ mem_union_right _ (mem_image_of_mem _ h))
      (fun h ↦
        let ⟨u, hu, he⟩ := mem_image.mp h
        have e : -x = u := (congrArg Neg.neg he.symm).trans (neg_neg u)
        e.symm ▸ mem_union_left _ hu)
  ⟨S, hc.trans (card_le_card subset_union_left), neg, fun _ hx ↦
    (mem_union.mp hx).elim (hH _) fun h ↦
      let ⟨u, hu, he⟩ := mem_image.mp h
      have ht : ‖-u‖ ≤ t := (norm_neg u).trans_le (hH u hu).2
      he ▸ And.intro (A.neg_mem (hH u hu).1) ht⟩

end Shifts

section Geometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P B : Finset V}

/-- Every triple of distinct points is noncollinear. -/
def NoThree (P : Finset V) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → ¬ Collinear ℝ ({x, y, z} : Set V)

/-- Each point of a separated thin shell strictly supports the shell in its own
radial direction. This excludes middle points for every division ratio. -/
private lemma radial {x y : V} {δ : ℝ} (hw : ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ δ)
    (hd : δ < ‖y - x‖ ^ 2) : 0 < ⟪y, y - x⟫ :=
  have e : ‖x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, y - x⟫ + ‖y - x‖ ^ 2 :=
    (congrArg (fun v ↦ ‖v‖ ^ 2) (sub_sub_cancel y x)).symm.trans (norm_sub_sq_real y (y - x))
  by linarith only [e, hw, hd]

/-- Thin shell lemma. Squared distances strictly exceed the entire spread of squared
norms. The dimension and the absolute shell radius are unrestricted. -/
theorem thin_shell {δ : ℝ}
    (hw : ∀ x ∈ P, ∀ y ∈ P, ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ δ)
    (hd : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ < ‖x - y‖ ^ 2) : NoThree P :=
  have aux : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → ¬ Wbtw ℝ x y z :=
    fun x hx y hy z hz hxy hyz h ↦
      have h₁ := radial (hw x hx y hy) (hd y hy x hx hxy.symm)
      have h₂ := radial (hw z hz y hy) (hd y hy z hz hyz)
      have ray : SameRay ℝ (y - x) (z - y) := h.sameRay_vsub
      let ⟨r, hr, he⟩ := ray.exists_pos_left (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr hyz.symm)
      have h₃ : 0 < ⟪y, z - y⟫ :=
        (mul_pos hr h₁).trans_eq ((real_inner_smul_right y (y - x) r).symm.trans
          (congrArg (fun v ↦ ⟪y, v⟫) he))
      have h₄ : ⟪y, z - y⟫ = -⟪y, y - z⟫ :=
        (congrArg (fun v ↦ ⟪y, v⟫) (neg_sub y z).symm).trans (inner_neg_right _ _)
      (neg_neg_of_pos h₂).not_gt (h₃.trans_eq h₄)
  fun x hx y hy z hz hxy hyz hxz h ↦
    h.wbtw_or_wbtw_or_wbtw.elim (aux x hx y hy z hz hxy hyz)
      (fun e ↦ e.elim (aux y hy z hz x hx hyz hxz.symm) (aux z hz x hx y hy hxz.symm hxy))

/-- Four distinct points with a repeated ordered difference. -/
def HasParallelogram {G : Type*} [AddCommGroup G] (P : Finset G) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    c ≠ d ∧ a - b = c - d

private lemma no_midpoint (h : NoThree P) {x y z : V} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hxy : x ≠ y) (he : midpoint ℝ x z = y) : False :=
  have hxz : x ≠ z := fun e ↦ hxy (((congrArg (midpoint ℝ x) e).symm.trans
    (midpoint_self ℝ x)).symm.trans he)
  have hyz : y ≠ z := fun e ↦ hxz ((midpoint_eq_right_iff ℝ).mp (he.trans e))
  h x hx y hy z hz hxy hyz hxz (he ▸ (wbtw_midpoint ℝ x z).collinear)

/-- In the absence of collinear triples, a nontrivial repeated difference always
gives four distinct vertices. -/
theorem parallelogram_of_not_sidon (h : NoThree P) (hs : ¬ Sidon P) : HasParallelogram P :=
  Classical.byContradiction fun hn ↦
    hs fun a ha b hb c hc d hd hab he ↦
      if hac : a = c then
        ⟨hac, sub_right_inj.mp ((congrArg (· - b) hac.symm).trans he)⟩
      else
        have hbd : b ≠ d := fun e ↦ hac (sub_left_inj.mp
          (he.trans (congrArg (c - ·) e.symm)))
        have hcd : c ≠ d := sub_ne_zero.mp (he ▸ sub_ne_zero.mpr hab)
        have hm : midpoint ℝ a d = midpoint ℝ b c :=
          (midpoint_eq_midpoint_iff_vsub_eq_vsub ℝ).mpr he
        have had : a ≠ d := fun e ↦ no_midpoint h hb ha hc hab.symm
          (hm.symm.trans ((congrArg (midpoint ℝ a) e.symm).trans (midpoint_self ℝ a)))
        have hbc : b ≠ c := fun e ↦ no_midpoint h ha hb hd hab
          (hm.trans ((congrArg (midpoint ℝ b) e.symm).trans (midpoint_self ℝ b)))
        (hn ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, he⟩).elim

/-- Two triangles whose unordered vertex sets differ and whose circumradii coincide.
Mathlib triangles already include affine independence. -/
def RepeatedRadius (P : Finset V) : Prop :=
  ∃ s t : Affine.Triangle ℝ V, Set.range s.points ⊆ P ∧ Set.range t.points ⊆ P ∧
    Set.range s.points ≠ Set.range t.points ∧ s.circumradius = t.circumradius

/-- Reflection in the common midpoint carries one triangle onto a different triangle
of the same circumradius. No assumption about circles through four points is needed. -/
theorem repeated_radius (h : NoThree P) (hp : HasParallelogram P) : RepeatedRadius P :=
  let ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, _, _, he⟩ := hp
  let s : Affine.Triangle ℝ V :=
    ⟨![a, b, c], affineIndependent_iff_not_collinear_set.mpr (h a ha b hb c hc hab hbc hac)⟩
  let f := (AffineIsometryEquiv.pointReflection ℝ (midpoint ℝ a d)).toAffineIsometry
  let t := s.map f.toAffineMap f.injective
  have hm : midpoint ℝ a d = midpoint ℝ b c :=
    (midpoint_eq_midpoint_iff_vsub_eq_vsub ℝ).mpr he
  have hfa : f a = d := AffineIsometryEquiv.pointReflection_midpoint_left a d
  have hfb : f b = c := (congrArg (fun m ↦ AffineIsometryEquiv.pointReflection ℝ m b) hm).trans
    (AffineIsometryEquiv.pointReflection_midpoint_left b c)
  have hfc : f c = b := (congrArg (fun m ↦ AffineIsometryEquiv.pointReflection ℝ m c) hm).trans
    (AffineIsometryEquiv.pointReflection_midpoint_right b c)
  have rs : Set.range s.points = {a, b, c} := by
    simp only [s, Matrix.range_cons, Matrix.range_empty, Set.singleton_union, Set.union_empty]
  have rt : Set.range t.points = {d, c, b} :=
    calc
      _ = f '' Set.range s.points := Set.range_comp f s.points
      _ = _ := by rw [rs, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
        hfa, hfb, hfc]
  have ms : Set.range s.points ⊆ P :=
    rs.symm ▸ Set.insert_subset ha (Set.insert_subset hb (Set.singleton_subset_iff.mpr hc))
  have mt : Set.range t.points ⊆ P :=
    rt.symm ▸ Set.insert_subset hd (Set.insert_subset hc (Set.singleton_subset_iff.mpr hb))
  have ne : Set.range s.points ≠ Set.range t.points := fun e ↦
    have ha' : a ∈ ({d, c, b} : Set V) :=
      (rs.symm.trans (e.trans rt)) ▸ Set.mem_insert a ({b, c} : Set V)
    (Set.mem_insert_iff.mp ha').elim had fun h' ↦
      (Set.mem_insert_iff.mp h').elim hac fun h'' ↦ hab (Set.mem_singleton_iff.mp h'')
  ⟨s, t, ms, mt, ne, (s.circumradius_map f).symm⟩

/-- A rainbow set with no collinear triple is Sidon. -/
theorem sidon_of_rainbow (h : NoThree P) (hr : ¬ RepeatedRadius P) : Sidon P :=
  Classical.byContradiction fun hs ↦ hr (repeated_radius h (parallelogram_of_not_sidon h hs))

private lemma noThree_subset (h : NoThree P) (hB : B ⊆ P) : NoThree B :=
  fun x hx y hy z hz ↦ h x (hB hx) y (hB hy) z (hB hz)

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
    NoThree P ∧ ∀ B ⊆ P, B.card = k → HasParallelogram B ∧ RepeatedRadius B :=
  let ⟨_, hm, hsym, hS⟩ := symmetric_shifts A hk f hT hf hn
  have hp : NoThree P := thin_shell hw fun x hx y hy hxy ↦
    have hv := A.sub_mem (hP x hx).1 (hP y hy).1
    hsep _ ((sub_sub_sub_cancel_right x y z) ▸ hv) (sub_ne_zero.mpr hxy)
  ⟨hp, fun B hB he ↦
    have hb := noThree_subset hp hB
    have hs : ¬ Sidon B := fun h ↦
      have bound := coset_ball A z h (fun x hx ↦ hP x (hB hx)) hS hsym (he.trans_le hm) hU
      hu.not_ge ((congrArg (· ^ 2) he.symm).trans_le bound)
    have para := parallelogram_of_not_sidon hb hs
    ⟨para, repeated_radius hb para⟩⟩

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

private def area (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

private def cyclicDet (x y z : Plane) : ℝ :=
  area y z * ‖x‖ ^ 2 + area z x * ‖y‖ ^ 2 + area x y * ‖z‖ ^ 2

private lemma plane_sq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  (EuclideanSpace.real_norm_sq_eq x).trans (Fin.sum_univ_two _)

private lemma norm_on_circle (x m : Plane) (h : ‖x - m‖ = ‖m‖) :
    ‖x‖ ^ 2 = 2 * m 0 * x 0 + 2 * m 1 * x 1 :=
  have hh : (x 0 - m 0) ^ 2 + (x 1 - m 1) ^ 2 = m 0 ^ 2 + m 1 ^ 2 :=
    (plane_sq (x - m)).symm.trans ((congrArg (· ^ 2) h).trans (plane_sq m))
  by linarith only [plane_sq x, hh]

private lemma det_zero {a b c d : Plane} (h : Cospherical ({a, b, c, d} : Set Plane)) :
    cyclicDet (b - a) (c - a) (d - a) = 0 :=
  let ⟨o, r, ho⟩ := h
  have hm : ∀ x ∈ ({a, b, c, d} : Set Plane),
      ‖x - a‖ ^ 2 = 2 * (o - a) 0 * (x - a) 0 + 2 * (o - a) 1 * (x - a) 1 :=
    fun x hx ↦ norm_on_circle _ _ (calc
      ‖x - a - (o - a)‖ = ‖x - o‖ := congrArg norm (sub_sub_sub_cancel_right _ _ _)
      _ = dist x o := (dist_eq_norm x o).symm
      _ = r := ho x hx
      _ = dist a o := (ho a (Set.mem_insert a _)).symm
      _ = ‖o - a‖ := (dist_comm a o).trans (dist_eq_norm o a))
  have h₁ := hm b (Or.inr (Or.inl rfl))
  have h₂ := hm c (Or.inr (Or.inr (Or.inl rfl)))
  have h₃ := hm d (Or.inr (Or.inr (Or.inr rfl)))
  have cancel (x y z m : Plane) :
      area y z * (2 * m 0 * x 0 + 2 * m 1 * x 1) +
      area z x * (2 * m 0 * y 0 + 2 * m 1 * y 1) +
      area x y * (2 * m 0 * z 0 + 2 * m 1 * z 1) = 0 := by
    simp only [area]; ring
  by simpa only [cyclicDet, h₁, h₂, h₃] using cancel (b - a) (c - a) (d - a) (o - a)

private def planeMap {V : Type*} [AddCommGroup V] [Module ℝ V] (f g : V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] Plane :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi (φ := fun _ : Fin 2 ↦ ℝ) ![f, g])

private def coord (j : Fin 2) : Plane →ₗ[ℝ] ℝ :=
  (LinearMap.proj j).comp (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap

private def shear (r : ℝ) : Plane →ₗ[ℝ] Plane :=
  planeMap (coord 0 + r • coord 1) (coord 1)

private lemma shear_fst (r : ℝ) (x : Plane) : shear r x 0 = x 0 + r * x 1 := rfl

private lemma shear_snd (r : ℝ) (x : Plane) : shear r x 1 = x 1 := rfl

private lemma area_shear (r : ℝ) (x y : Plane) : area (shear r x) (shear r y) = area x y :=
  show (x 0 + r * x 1) * y 1 - x 1 * (y 0 + r * y 1) = x 0 * y 1 - x 1 * y 0 by ring

private lemma shear_inj (r : ℝ) : Function.Injective (shear r) :=
  fun x y h ↦
    have he : x 1 = y 1 := (shear_snd r x).symm.trans
      ((congrArg (fun v : Plane ↦ v 1) h).trans (shear_snd r y))
    have h₀ : x 0 + r * x 1 = y 0 + r * y 1 := congrArg (fun v : Plane ↦ v 0) h
    have he' : x 0 = y 0 := add_right_cancel (h₀.trans (congrArg (y 0 + r * ·) he.symm))
    PiLp.ext fun i ↦ Fin.cases he' (fun j ↦ Fin.cases he (fun k ↦ Fin.elim0 k) j) i

/-- If a weighted sum of squared lengths vanished under every shear, it would
annihilate all quadratic forms. Evaluate the product of the two linear forms
vanishing on the first two vectors to isolate the third. -/
private lemma shear_polynomial (a b c d e f A B D : ℝ)
    (h : D * (a * f - b * e) * (c * f - d * e) ≠ 0) :
    ∀ᶠ r : ℝ in cofinite,
      A * ((a + r * b) ^ 2 + b ^ 2) + B * ((c + r * d) ^ 2 + d ^ 2) +
      D * ((e + r * f) ^ 2 + f ^ 2) ≠ 0 :=
  let q (u v : ℝ) : ℝ[X] := (Polynomial.C u + Polynomial.X * Polynomial.C v) ^ 2 +
    Polynomial.C v ^ 2
  let p := Polynomial.C A * q a b + Polynomial.C B * q c d + Polynomial.C D * q e f
  have ev (r : ℝ) : p.eval r =
      A * ((a + r * b) ^ 2 + b ^ 2) + B * ((c + r * d) ^ 2 + d ^ 2) +
      D * ((e + r * f) ^ 2 + f ^ 2) := by
    simp only [p, q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
  have hp : p ≠ 0 := fun hz ↦
    have he (r : ℝ) :
        A * ((a + r * b) ^ 2 + b ^ 2) + B * ((c + r * d) ^ 2 + d ^ 2) +
        D * ((e + r * f) ^ 2 + f ^ 2) = 0 :=
      (ev r).symm.trans ((congrArg (Polynomial.eval r) hz).trans Polynomial.eval_zero)
    h (by
      linear_combination
        (2 * b * d - a * c) * he 0 +
        ((a * c - b * d) / 2 - (a * d + b * c) / 4) * he 1 +
        ((a * c - b * d) / 2 + (a * d + b * c) / 4) * he (-1))
  (Polynomial.eventually_eval_ne_zero_cofinite hp).mono fun r hr ↦ (ev r) ▸ hr

private lemma shear_good (x y z : Plane)
    (hxy : area x y ≠ 0) (hxz : area x z ≠ 0) (hyz : area y z ≠ 0) :
    ∀ᶠ r : ℝ in cofinite, cyclicDet (shear r x) (shear r y) (shear r z) ≠ 0 :=
  (shear_polynomial (x 0) (x 1) (y 0) (y 1) (z 0) (z 1)
    (area y z) (area z x) (area x y)
    (mul_ne_zero (mul_ne_zero hxy hxz) hyz)).mono fun r hr ↦ by
      simpa only [cyclicDet, area_shear, plane_sq, shear_fst, shear_snd] using hr

private lemma area_noncollinear {x y z : Plane} (hxy : x ≠ y)
    (h : area (y - x) (z - x) ≠ 0) : ¬ Collinear ℝ ({x, y, z} : Set Plane) :=
  fun hc ↦
    have hm := hc.mem_affineSpan_of_mem_of_ne (Set.mem_insert x _)
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hxy
    let ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
    have he : z - x = r • (y - x) :=
      sub_eq_iff_eq_add.mpr (hr.symm.trans (AffineMap.lineMap_apply x y r))
    have hz (v : Plane) : area v (r • v) = 0 :=
      show v 0 * (r * v 1) - v 1 * (r * v 0) = 0 by ring
    h (he.symm ▸ hz (y - x))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : Finset V}

private lemma avoid_zero {ι : Type*} [Finite ι] (v : ι → V) :
    ∃ f : V →ₗ[ℝ] ℝ, ∀ i, v i ≠ 0 → f (v i) ≠ 0 :=
  let ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i : {j // v j ≠ 0} ↦ v i.1) (fun i ↦ i.2)
  ⟨f, fun i hi ↦ hf ⟨i, hi⟩⟩

/-- Two linear functionals suffice to keep all pairs distinct and all triangle
areas nonzero. Choose the first on differences, the second on a new finite family. -/
private lemma first_projection (h : NoThree P) :
    ∃ F : V →ₗ[ℝ] Plane, Set.InjOn F P ∧
      ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        area (F (y - x)) (F (z - x)) ≠ 0 :=
  let ⟨f, hf⟩ := avoid_zero fun p : P × P ↦ p.1.val - p.2.val
  have hf' : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → f (x - y) ≠ 0 :=
    fun x hx y hy hn ↦ hf (⟨x, hx⟩, ⟨y, hy⟩) (sub_ne_zero.mpr hn)
  let v (x y z : V) := f (y - x) • (z - x) - f (z - x) • (y - x)
  let ⟨g, hg⟩ := avoid_zero fun p : P × P × P ↦ v p.1.val p.2.1.val p.2.2.val
  let F := planeMap f g
  have hi : Set.InjOn F P := fun x hx y hy e ↦
    have he : f x = f y := congrArg (fun u : Plane ↦ u 0) e
    Classical.byContradiction fun hn ↦ hf' x hx y hy hn ((map_sub f x y).trans (sub_eq_zero.mpr he))
  ⟨F, hi, fun x hx y hy z hz hxy hxz hyz ↦
    have hn : v x y z ≠ 0 := fun he ↦
      have hne := hf' y hy x hx hxy.symm
      have hs : z - x = (f (y - x))⁻¹ • f (z - x) • (y - x) :=
        (inv_smul_smul₀ hne (z - x)).symm.trans
          (congrArg ((f (y - x))⁻¹ • ·) (sub_eq_zero.mp he))
      have hm : z ∈ affineSpan ℝ ({x, y} : Set V) :=
        mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
          ⟨(f (y - x))⁻¹ * f (z - x), (AffineMap.lineMap_apply _ _ _).trans
            ((congrArg (· + x) (mul_smul _ _ (y - x))).trans (sub_eq_iff_eq_add.mp hs).symm)⟩
      h z hz x hx y hy hxz.symm hxy hyz.symm (collinear_insert_of_mem_affineSpan_pair hm)
    have hn' : g (v x y z) ≠ 0 := hg (⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩) hn
    have e : g (v x y z) = f (y - x) * g (z - x) - g (y - x) * f (z - x) := by
      simp [v, mul_comm]
    fun he ↦ hn' (e.trans he)⟩

/-- Every finite set without collinear triples admits a linear projection into
the Euclidean plane, injective on the set, whose image is in general position. -/
theorem planar_projection (h : NoThree P) :
    ∃ T : V →ₗ[ℝ] Plane, Set.InjOn T P ∧ GeneralPosition (P.image T) :=
  let ⟨F, hi, ha⟩ := first_projection h
  let L (r : ℝ) := (shear r).comp F
  have good : ∀ᶠ r : ℝ in cofinite,
      ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, ∀ w ∈ P, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w →
        z ≠ w → cyclicDet (L r (y - x)) (L r (z - x)) (L r (w - x)) ≠ 0 :=
    (eventually_all_finite P.finite_toSet).mpr fun x hx ↦
    (eventually_all_finite P.finite_toSet).mpr fun y hy ↦
    (eventually_all_finite P.finite_toSet).mpr fun z hz ↦
    (eventually_all_finite P.finite_toSet).mpr fun w hw ↦
    eventually_all.mpr fun hxy ↦ eventually_all.mpr fun hxz ↦ eventually_all.mpr fun hxw ↦
    eventually_all.mpr fun hyz ↦ eventually_all.mpr fun hyw ↦ eventually_all.mpr fun hzw ↦
      shear_good _ _ _ (ha x hx y hy z hz hxy hxz hyz) (ha x hx y hy w hw hxy hxw hyw)
        (ha x hx z hz w hw hxz hxw hzw)
  let ⟨r, hr⟩ := good.exists
  let T := L r
  have hit : Set.InjOn T P := fun _ hx _ hy e ↦ hi hx hy (shear_inj r e)
  have h₃ : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, T x ≠ T y → T y ≠ T z → T x ≠ T z →
      ¬ Collinear ℝ ({T x, T y, T z} : Set Plane) :=
    fun x hx y hy z hz hxy hyz hxz ↦
      have hb := ha x hx y hy z hz (mt (congrArg T) hxy) (mt (congrArg T) hxz)
        (mt (congrArg T) hyz)
      have hc : area (T (y - x)) (T (z - x)) ≠ 0 :=
        fun he ↦ hb ((area_shear r _ _).symm.trans he)
      area_noncollinear hxy (by simpa only [map_sub] using hc)
  have h₄ : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, ∀ w ∈ P, T x ≠ T y → T x ≠ T z → T x ≠ T w →
      T y ≠ T z → T y ≠ T w → T z ≠ T w →
      ¬ Cospherical ({T x, T y, T z, T w} : Set Plane) :=
    fun x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw hc ↦
      have hd := hr x hx y hy z hz w hw (mt (congrArg T) hxy) (mt (congrArg T) hxz)
        (mt (congrArg T) hxw) (mt (congrArg T) hyz) (mt (congrArg T) hyw) (mt (congrArg T) hzw)
      hd (by simpa only [map_sub] using det_zero hc)
  ⟨T, hit, by simpa only [GeneralPosition, NoThree, forall_mem_image] using And.intro h₃ h₄⟩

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

private lemma map_parallelogram (T : V →ₗ[ℝ] Plane) (hi : Set.InjOn T P)
    (hp : HasParallelogram P) : HasParallelogram (P.image T) :=
  let ⟨a, ha, b, hb, c, hc, d, hd, ab, ac, ad, bc, bd, cd, he⟩ := hp
  ⟨T a, mem_image_of_mem _ ha, T b, mem_image_of_mem _ hb, T c, mem_image_of_mem _ hc,
    T d, mem_image_of_mem _ hd, (hi.ne_iff ha hb).mpr ab, (hi.ne_iff ha hc).mpr ac,
    (hi.ne_iff ha hd).mpr ad, (hi.ne_iff hb hc).mpr bc, (hi.ne_iff hb hd).mpr bd,
    (hi.ne_iff hc hd).mpr cd, (map_sub T a b).symm.trans ((congrArg T he).trans (map_sub T c d))⟩

/-- The planar projection preserves the number of points and carries every
parallelogram through to the image, including in every prescribed subset. -/
theorem planar_obstruction (hk : k ≤ P.card) (h : NoThree P)
    (hp : ∀ B ⊆ P, B.card = k → HasParallelogram B) :
    ∃ T : V →ₗ[ℝ] Plane, Set.InjOn T P ∧ (P.image T).card = P.card ∧
      Obstruction (P.image T) k :=
  let ⟨T, hi, hg⟩ := planar_projection h
  have he := card_image_of_injOn hi
  ⟨T, hi, he, hk.trans_eq he.symm, hg, fun B hb hc ↦
    let ⟨C, hC, e⟩ := subset_image_iff.mp hb
    have hi' : Set.InjOn T C := hi.mono (coe_subset.mpr hC)
    have hck : C.card = k := (card_image_of_injOn hi').symm.trans ((congrArg card e).trans hc)
    have hB : HasParallelogram B := e ▸ map_parallelogram T hi' (hp C hC hck)
    ⟨hB, repeated_radius (noThree_subset hg.1 hb) hB⟩⟩

/-- A finite obstruction rules out every forcing size up to its cardinality. -/
theorem threshold_gt {Q : Finset Plane} {n : ℕ} (hQ : Obstruction Q k)
    (hn : ForcesRainbow n k) : Q.card < n :=
  lt_of_not_ge fun hle ↦
    let ⟨S, hs, he⟩ := exists_subset_card_eq hle
    have hg : GeneralPosition S :=
      ⟨noThree_subset hQ.2.1.1 hs, fun a ha b hb c hc d hd ↦
        hQ.2.1.2 a (hs ha) b (hs hb) c (hs hc) d (hs hd)⟩
    let ⟨B, hB, hc, hr⟩ := hn S hg he
    hr (hQ.2.2 B (hB.trans hs) hc).2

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
      ∀ n : ℕ, ForcesRainbow n k → P.card < n :=
  let ⟨h, hp⟩ := shell_obstruction A z hk f hP hw hsep hT hf hn hU hu
  let ⟨L, _, he, hQ⟩ := planar_obstruction hkP h fun B hb hc ↦ (hp B hb hc).1
  ⟨⟨P.image L, he, hQ⟩, fun _ hn' ↦ he.symm.trans_lt (threshold_gt hQ hn')⟩

end Transfer

end Circumradii

open Finset
open scoped Classical

namespace Circumradii

section Averaging

variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
variable [Fintype (Module.Dual K W)]

/-- The fraction of functionals killing a fixed nonzero vector is at most `1 / |K|`.
Translate a vanishing functional by a scalar multiple of a normalized one. -/
private lemma zero_hits {v : W} (hv : v ≠ 0) :
    Fintype.card K * (∑ f : Module.Dual K W, if f v = 0 then 1 else 0) ≤
      Fintype.card (Module.Dual K W) :=
  let ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K hv
  let Z := univ.filter fun f : Module.Dual K W ↦ f v = 0
  let F := fun p : K × Module.Dual K W ↦ p.2 + p.1 • g
  have val : ∀ p ∈ univ ×ˢ Z, F p v = p.1 := fun p hp ↦
    have hz := (mem_filter.mp (mem_product.mp hp).2).2
    by simp only [F, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hz, hg,
      zero_add, mul_one]
  have hi : Set.InjOn F (univ ×ˢ Z : Finset (K × Module.Dual K W)) := fun p hp q hq he ↦
    have he₁ := (val p hp).symm.trans
      ((congrArg (fun f : Module.Dual K W ↦ f v) he).trans (val q hq))
    Prod.ext he₁ (add_right_cancel (he.trans (congrArg (fun a ↦ q.2 + a • g) he₁.symm)))
  have hc := card_le_card_of_injOn F (t := univ) (fun _ _ ↦ mem_univ _) hi
  by simpa only [card_product, card_univ, Z, card_filter] using hc

variable {V : Type*}

/-- Total charge for a fixed shell point, summed over the whole dual space.
The diagonal contributes once per functional. -/
private lemma anchor_sum {x : V} {U : Finset V} (ρ : V → W)
    (hρ : ∀ y ∈ U, y ≠ x → ρ y ≠ ρ x) :
    Fintype.card K * (∑ f : Module.Dual K W, (U.filter fun y ↦ f (ρ y) = f (ρ x)).card) ≤
      (U.card + Fintype.card K) * Fintype.card (Module.Dual K W) :=
  let q := Fintype.card K
  let d := Fintype.card (Module.Dual K W)
  let C := fun (f : Module.Dual K W) (y : V) ↦ if f (ρ y) = f (ρ x) then 1 else 0
  have point : ∀ y ∈ U, q * (∑ f, C f y) ≤ d + (if y = x then q * d else 0) :=
    fun y hy ↦
      if he : y = x then
        by simp [C, he, d]
      else
        have hoff := zero_hits (K := K) (sub_ne_zero.mpr (hρ y hy he))
        by simpa only [C, q, d, map_sub, sub_eq_zero, ite_eq_right he, add_zero] using hoff
  have diag : (∑ y ∈ U, if y = x then q * d else 0) ≤ q * d :=
    (sum_ite_eq' U x (fun _ ↦ q * d)).trans_le (by split <;> omega)
  calc
    _ = q * (∑ f, ∑ y ∈ U, C f y) := by simp only [q, C, card_filter]
    _ = ∑ y ∈ U, q * (∑ f, C f y) := by rw [sum_comm, mul_sum]
    _ ≤ ∑ y ∈ U, (d + if y = x then q * d else 0) := sum_le_sum point
    _ = (U.card * d) + (∑ y ∈ U, if y = x then q * d else 0) := by
      rw [sum_add_distrib, sum_const_nat (fun _ _ ↦ rfl)]
    _ ≤ U.card * d + q * d := Nat.add_le_add_left diag _
    _ = _ := (add_mul U.card q d).symm

private lemma short_sum {S : Finset V} (ρ : V → W) (hρ : ∀ y ∈ S, ρ y ≠ 0) :
    Fintype.card K * (∑ f : Module.Dual K W, (S.filter fun y ↦ f (ρ y) = 0).card) ≤
      S.card * Fintype.card (Module.Dual K W) :=
  let C := fun (f : Module.Dual K W) (y : V) ↦ if f (ρ y) = 0 then 1 else 0
  calc
    _ = Fintype.card K * (∑ f, ∑ y ∈ S, C f y) := by simp only [C, card_filter]
    _ = ∑ y ∈ S, Fintype.card K * (∑ f, C f y) := by rw [sum_comm, mul_sum]
    _ ≤ ∑ _y ∈ S, Fintype.card (Module.Dual K W) :=
      sum_le_sum fun y hy ↦ zero_hits (K := K) (hρ y hy)
    _ = _ := sum_const_nat (fun _ _ ↦ rfl)

/-- Give each bad anchored ball weight eight per point and each short kernel
vector weight `k²` per anchor. The averaged charge is below half the budget. -/
private lemma small_charge {P U S : Finset V} {k : ℕ} (ρ : V → W) (hp : 0 < P.card)
    (hρ : ∀ x ∈ P, ∀ y ∈ U, y ≠ x → ρ y ≠ ρ x) (hs : ∀ y ∈ S, ρ y ≠ 0)
    (hn : 2 * (8 * (U.card + Fintype.card K) + k ^ 2 * S.card) < k ^ 2 * Fintype.card K) :
    ∃ f : Module.Dual K W,
      2 * (8 * (∑ x ∈ P, (U.filter fun y ↦ f (ρ y) = f (ρ x)).card) +
        k ^ 2 * P.card * (S.filter fun y ↦ f (ρ y) = 0).card) < k ^ 2 * P.card :=
  let q := Fintype.card K
  let d := Fintype.card (Module.Dual K W)
  let u := fun (f : Module.Dual K W) (x : V) ↦ (U.filter fun y ↦ f (ρ y) = f (ρ x)).card
  let s := fun f : Module.Dual K W ↦ (S.filter fun y ↦ f (ρ y) = 0).card
  let charge := fun f ↦ 2 * (8 * (∑ x ∈ P, u f x) + k ^ 2 * P.card * s f)
  have hu : q * (∑ f, ∑ x ∈ P, u f x) ≤ P.card * ((U.card + q) * d) :=
    calc
      _ = ∑ x ∈ P, q * (∑ f, u f x) := by rw [sum_comm, mul_sum]
      _ ≤ ∑ _x ∈ P, (U.card + q) * d :=
        sum_le_sum fun x hx ↦ anchor_sum (K := K) ρ (hρ x hx)
      _ = _ := sum_const_nat (fun _ _ ↦ rfl)
  have ha : (∑ f, q * charge f) < ∑ _f : Module.Dual K W, q * (k ^ 2 * P.card) :=
    calc
      _ = 2 * (8 * (q * ∑ f, ∑ x ∈ P, u f x) + k ^ 2 * P.card * (q * ∑ f, s f)) := by
        simp only [charge, mul_sum, mul_add, sum_add_distrib, mul_left_comm q]
      _ ≤ 2 * (8 * (P.card * ((U.card + q) * d)) + k ^ 2 * P.card * (S.card * d)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hu)
          (Nat.mul_le_mul_left _ (short_sum (K := K) ρ hs)))
      _ = P.card * d * (2 * (8 * (U.card + q) + k ^ 2 * S.card)) := by ring
      _ < P.card * d * (k ^ 2 * q) :=
        Nat.mul_lt_mul_of_pos_left hn (Nat.mul_pos hp Fintype.card_pos)
      _ = d * (q * (k ^ 2 * P.card)) := by ring
      _ = _ := (sum_const_nat (fun _ _ ↦ rfl)).symm
  let ⟨f, _, hf⟩ := exists_lt_of_sum_lt ha
  ⟨f, Nat.lt_of_mul_lt_mul_left hf⟩

omit [Field K] in
private lemma large_fiber {P U : Finset V} {k m : ℕ} (g : V → K)
    (hm : 2 * Fintype.card K * m ≤ P.card)
    (hu : 2 * (8 * (∑ x ∈ P, (U.filter fun y ↦ g y = g x).card)) < k ^ 2 * P.card) :
    ∃ b : K, m ≤ (P.filter fun x ↦ g x = b).card ∧
      8 * (U.filter fun y ↦ g y = b).card < k ^ 2 :=
  Classical.byContradiction fun bad ↦
    let C := fun x ↦ (U.filter fun y ↦ g y = g x).card
    let F := fun b ↦ P.filter fun x ↦ g x = b
    have bound : ∀ b, k ^ 2 * (F b).card ≤ k ^ 2 * m + 8 * (∑ x ∈ F b, C x) :=
      fun b ↦
        if he : m ≤ (F b).card then
          have hh : ∀ x ∈ F b, k ^ 2 ≤ 8 * C x := fun x hx ↦
            have e : g x = b := (mem_filter.mp hx).2
            have h : k ^ 2 ≤ 8 * (U.filter fun y ↦ g y = b).card :=
              le_of_not_gt fun hlt ↦ bad ⟨b, he, hlt⟩
            by simpa only [C, e] using h
          calc
            _ = ∑ _x ∈ F b, k ^ 2 := (mul_comm _ _).trans (sum_const_nat (fun _ _ ↦ rfl)).symm
            _ ≤ ∑ x ∈ F b, 8 * C x := sum_le_sum hh
            _ = _ := (mul_sum _ _ _).symm
            _ ≤ _ := Nat.le_add_left _ _
        else
          (Nat.mul_le_mul_left _ (le_of_not_ge he)).trans (Nat.le_add_right _ _)
    have hs : k ^ 2 * P.card ≤ Fintype.card K * (k ^ 2 * m) + 8 * (∑ x ∈ P, C x) :=
      have hcard : P.card = ∑ b, (F b).card :=
        card_eq_sum_card_fiberwise (f := g) (fun _ _ ↦ mem_univ _)
      calc
        _ = ∑ b, k ^ 2 * (F b).card := by rw [hcard, mul_sum]
        _ ≤ ∑ b, (k ^ 2 * m + 8 * (∑ x ∈ F b, C x)) :=
          sum_le_sum fun b _ ↦ bound b
        _ = _ := by
          rw [sum_add_distrib, sum_const_nat (fun _ _ ↦ rfl), card_univ, ← mul_sum,
            sum_fiberwise P g C]
    have he : 2 * (Fintype.card K * (k ^ 2 * m)) ≤ k ^ 2 * P.card :=
      (show 2 * (Fintype.card K * (k ^ 2 * m)) = k ^ 2 * (2 * Fintype.card K * m) by
        ring).trans_le (Nat.mul_le_mul_left _ hm)
    have hu' : 2 * (8 * (∑ x ∈ P, C x)) < k ^ 2 * P.card := hu
    by omega

end Averaging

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
      m ≤ (P.filter fun x ↦ f (ρ x) = b).card ∧ 8 * (U.filter fun y ↦ f (ρ y) = b).card < k ^ 2 :=
  have : Finite (Module.Dual K W) :=
    Finite.of_injective (fun f : Module.Dual K W ↦ (f : W → K)) LinearMap.coe_injective
  let _ := Fintype.ofFinite (Module.Dual K W)
  let ⟨f, hf⟩ := small_charge (K := K) ρ hp hρ hs hn
  have hu : 2 * (8 * (∑ x ∈ P, (U.filter fun y ↦ f (ρ y) = f (ρ x)).card)) < k ^ 2 * P.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) hf
  let ⟨b, hb⟩ := large_fiber (fun y ↦ f (ρ y)) hm hu
  ⟨f, b, fun y hy e ↦
    have he : 1 ≤ (S.filter fun y ↦ f (ρ y) = 0).card :=
      card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, e⟩⟩
    have hh := Nat.mul_le_mul_left (k ^ 2 * P.card) he
    by omega, hb⟩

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
      ∀ n : ℕ, ForcesRainbow n k → m < n :=
  have hp := (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (Fintype.card_pos (α := K)))
    (hk.trans_le hkm)).trans_le hm
  let ⟨f, b, hf, h₁, h₂⟩ := select_fiber (K := K) ρ hp hm hρ hs hn
  let g := fun x ↦ f (ρ x)
  let P' := P.filter fun x ↦ g x = b
  let U' := U.filter fun y ↦ g y = b
  have hg : ∀ x ∈ L, ∀ y ∈ L, g (x - y) = g x - g y :=
    fun x hx y hy ↦ (congrArg f (hsub x hx y hy)).trans (map_sub f _ _)
  have h₀ : g 0 = 0 := by simpa using hg 0 L.zero_mem 0 L.zero_mem
  let A : AddSubgroup V := {
    carrier := {x | x ∈ L ∧ g x = 0}
    zero_mem' := ⟨L.zero_mem, h₀⟩
    add_mem' := fun {x y} hx hy ↦
      have hn' : g (-y) = 0 :=
        (congrArg g (zero_sub y).symm).trans ((hg 0 L.zero_mem y hy.1).trans
          (sub_eq_zero.mpr (h₀.trans hy.2.symm)))
      ⟨L.add_mem hx.1 hy.1, (congrArg g (sub_neg_eq_add x y).symm).trans
        ((hg x hx.1 _ (L.neg_mem hy.1)).trans (sub_eq_zero.mpr (hx.2.trans hn'.symm)))⟩
    neg_mem' := fun {x} hx ↦
      ⟨L.neg_mem hx.1, (congrArg g (zero_sub x).symm).trans ((hg 0 L.zero_mem x hx.1).trans
        (sub_eq_zero.mpr (h₀.trans hx.2.symm)))⟩ }
  have mk : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x - y ∈ A :=
    fun x hx y hy e ↦ ⟨L.sub_mem hx hy, (hg x hx y hy).trans (sub_eq_zero.mpr e)⟩
  have hkp : k ≤ P'.card := hkm.trans h₁
  let ⟨z, hz⟩ := card_pos.mp (hk.trans_le hkp)
  have ⟨hz₁, hz₂⟩ := mem_filter.mp hz
  have hzL := (hP z hz₁).1
  have hP' : ∀ x ∈ P', x - z ∈ A ∧ ‖x‖ ≤ R := fun x hx ↦
    have ⟨hx₁, hx₂⟩ := mem_filter.mp hx
    ⟨mk x (hP x hx₁).1 z hzL (hx₂.trans hz₂.symm), (hP x hx₁).2⟩
  have hsep : ∀ y ∈ A, y ≠ 0 → δ < ‖y‖ ^ 2 := fun y hy hnz ↦
    lt_of_not_ge fun hle ↦ hf y (hS y hy.1 hnz hle) hy.2
  have hU' : ∀ y : V, y - z ∈ A → ‖y‖ ≤ √(R ^ 2 + t ^ 2) → y ∈ U' := fun y hy hle ↦
    have hyL : y ∈ L := sub_add_cancel y z ▸ L.add_mem hy.1 hzL
    have he : g y = g z := sub_eq_zero.mp ((hg y hyL z hzL).symm.trans hy.2)
    mem_filter.mpr ⟨hU y hyL hle, he.trans hz₂⟩
  let ⟨⟨Q, hQ, hobs⟩, hbound⟩ := planar_shell A z hk hkp g hP'
    (fun x hx y hy ↦ hw x (mem_filter.mp hx).1 y (mem_filter.mp hy).1) hsep
    (fun x hx ↦ (hT x hx).2) (fun x hx y hy ↦ mk x (hT x hx).1 y (hT y hy).1) ht hU' h₂
  ⟨⟨Q, h₁.trans_eq hQ.symm, hobs⟩, fun n hn' ↦ h₁.trans_lt (hbound n hn')⟩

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
    ∃ P ⊆ A, n ≤ P.card ∧ ∀ x ∈ P, ∀ y ∈ P, ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ δ :=
  let v := fun x : V ↦ (‖x‖ ^ 2 - a) / δ
  let f := fun x ↦ ⌊v x⌋₊
  have hv : ∀ x ∈ A, 0 ≤ v x := fun x hx ↦ div_nonneg (sub_nonneg.mpr (hA x hx).1) hδ.le
  have hm : ∀ x ∈ A, f x ∈ range j := fun x hx ↦
    mem_range.mpr ((Nat.floor_lt (hv x hx)).mpr ((div_lt_iff₀ hδ).mpr
      (sub_lt_iff_lt_add'.mpr (hA x hx).2)))
  let ⟨b, _, hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hm
    (nonempty_range_iff.mpr hj.ne') ((congrArg (· * n) (card_range j)).trans_le hn)
  ⟨_, filter_subset _ _, hb, fun x hx y hy ↦
    have he : ⌊v x⌋₊ = ⌊v y⌋₊ := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have h₁ : v x < (⌊v y⌋₊ : ℝ) + 1 := he ▸ Nat.lt_floor_add_one (v x)
    have h₂ := Nat.floor_le (hv y (mem_filter.mp hy).1)
    have h₃ : v x - v y < 1 := by linarith only [h₁, h₂]
    have h₄ : (‖x‖ ^ 2 - a) - (‖y‖ ^ 2 - a) < 1 * δ :=
      (div_lt_iff₀ hδ).mp ((sub_div _ _ δ).trans_lt h₃)
    by linarith only [h₄]⟩

/-- A convenient sufficient condition for the sampling estimate. -/
theorem sampling_budget {u s q k : ℕ} (hq : 0 < q) (hk : 8 ≤ k)
    (hu : 64 * u ≤ q * k ^ 2) (hs : 8 * s ≤ q) :
    2 * (8 * (u + q) + k ^ 2 * s) < k ^ 2 * q :=
  have h₁ := Nat.mul_le_mul_right q (Nat.pow_le_pow_left hk 2)
  have h₂ := Nat.mul_le_mul_left (k ^ 2) hs
  by linarith only [hq, h₁, h₂, hu]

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
      ∀ n : ℕ, ForcesRainbow n k → m < n :=
  let ⟨_, hP, hm, hw⟩ := shell_bin hδ hj (fun x hx ↦ (hA x hx).2.2) hn
  lattice_obstruction L ρ hsub (lt_of_lt_of_le (by decide : 0 < 8) hk) hkm
    (fun x hx ↦ ⟨(hA x (hP hx)).1, (hA x (hP hx)).2.1⟩) hw hT hU hS
    (fun x hx ↦ hρ x (hP hx)) hs hm ht (sampling_budget Fintype.card_pos hk hu hshort)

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
    x ∈ integerBall d R ↔ (∀ i, ∃ n : ℤ, x i = n) ∧ ‖x‖ ≤ R :=
  let Z := Icc (-⌈R⌉) ⌈R⌉
  let lift := fun v : Fin d → Z ↦ (WithLp.toLp 2 fun i ↦ (v i).val : EuclideanSpace ℝ (Fin d))
  have fwd : x ∈ univ.image lift → ∀ i, ∃ n : ℤ, x i = n :=
    fun hx i ↦
      let ⟨v, _, he⟩ := mem_image.mp hx
      ⟨(v i).val, congrArg (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) he.symm⟩
  have rev : (∀ i, ∃ n : ℤ, x i = n) → ‖x‖ ≤ R → x ∈ univ.image lift :=
    fun h hx ↦
      let z := fun i ↦ Classical.choose (h i)
      have hz : ∀ i, x i = z i := fun i ↦ Classical.choose_spec (h i)
      have hmem : ∀ i, z i ∈ Z := fun i ↦
        have hle : |(z i : ℝ)| ≤ (⌈R⌉ : ℝ) :=
          (congrArg abs (hz i).symm).trans_le ((Real.norm_eq_abs _).symm.trans_le
            ((PiLp.norm_apply_le x i).trans (hx.trans (Int.le_ceil R))))
        have hi : |z i| ≤ ⌈R⌉ := Int.cast_le (R := ℝ) |>.mp (Int.cast_abs.trans_le hle)
        mem_Icc.mpr (abs_le.mp hi)
      mem_image.mpr ⟨fun i ↦ ⟨z i, hmem i⟩, mem_univ _, PiLp.ext fun i ↦ (hz i).symm⟩
  ⟨fun hx ↦ ⟨fwd (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩,
    fun h ↦ mem_filter.mpr ⟨rev h.1 h.2, h.2⟩⟩

private def grid (d : ℕ) : AddSubgroup (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ∀ i, ∃ n : ℤ, x i = n}
  zero_mem' := fun _ ↦ ⟨0, Int.cast_zero.symm⟩
  add_mem' := fun {_ _} hx hy i ↦
    let ⟨a, ha⟩ := hx i
    let ⟨b, hb⟩ := hy i
    ⟨a + b, (congrArg₂ (· + ·) ha hb).trans (Int.cast_add a b).symm⟩
  neg_mem' := fun {_} hx i ↦
    let ⟨a, ha⟩ := hx i
    ⟨-a, (congrArg Neg.neg ha).trans (Int.cast_neg a).symm⟩

private def residue {d : ℕ} (p : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ZMod p :=
  fun i ↦ (⌊x i⌋ : ZMod p)

private lemma residue_sub {d : ℕ} (p : ℕ) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ grid d)
    (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ grid d) :
    residue p (x - y) = residue p x - residue p y :=
  funext fun i ↦
    let ⟨a, ha⟩ := hx i
    let ⟨b, hb⟩ := hy i
    have he : (x - y) i = ((a - b : ℤ) : ℝ) :=
      (congrArg₂ (· - ·) ha hb).trans (Int.cast_sub a b).symm
    have aux {z : ℝ} {n : ℤ} (h : z = n) : (⌊z⌋ : ZMod p) = n :=
      congrArg (Int.cast : ℤ → ZMod p) ((congrArg Int.floor h).trans (Int.floor_intCast n))
    (aux he).trans ((Int.cast_sub a b).trans (congrArg₂ (· - ·) (aux ha).symm (aux hb).symm))

private lemma residue_ne_zero {d p : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ grid d)
    (hne : x ≠ 0) (hr : ‖x‖ < p) : residue p x ≠ 0 :=
  fun he ↦ hne (PiLp.ext fun i ↦
    let ⟨a, ha⟩ := hx i
    have eq : (a : ZMod p) = 0 :=
      have h : residue p x i = 0 := congrFun he i
      by simpa only [residue, ha, Int.floor_intCast] using h
    have hlt : |(a : ℝ)| < (p : ℝ) :=
      (congrArg abs ha.symm).trans_lt ((Real.norm_eq_abs _).symm.trans_lt
        ((PiLp.norm_apply_le x i).trans_lt hr))
    have ha' := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp eq)
      (Int.cast_lt (R := ℝ) |>.mp (Int.cast_abs.trans_lt (hlt.trans_eq (Int.cast_natCast p).symm)))
    ha.trans ((congrArg (Int.cast : ℤ → ℝ) ha').trans Int.cast_zero))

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
      ∀ n : ℕ, ForcesRainbow n k → m < n :=
  let A := integerBall d R \ integerBall d r
  let U := integerBall d √(R ^ 2 + t ^ 2)
  let S := (integerBall d √δ).erase 0
  have hA : ∀ x ∈ A, x ∈ grid d ∧ ‖x‖ ≤ R ∧ r ^ 2 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 < r ^ 2 + j * δ :=
    fun x hx ↦
      have ⟨hx₁, hx₂⟩ := mem_sdiff.mp hx
      have ⟨hi, hb⟩ := mem_integerBall.mp hx₁
      have hlt : r < ‖x‖ := lt_of_not_ge fun e ↦ hx₂ (mem_integerBall.mpr ⟨hi, e⟩)
      have hsq := (sq_le_sq₀ (norm_nonneg x) ((norm_nonneg x).trans hb)).mpr hb
      ⟨hi, hb, (sq_le_sq₀ hr (norm_nonneg x)).mpr hlt.le, hsq.trans_lt hw⟩
  have hρ : ∀ x ∈ A, ∀ y ∈ U, y ≠ x → residue p y ≠ residue p x :=
    fun x hx y hy hne e ↦
      have hxl := (hA x hx).1
      have ⟨hyl, hyb⟩ := mem_integerBall.mp hy
      have hlen := (norm_sub_le y x).trans_lt ((add_le_add hyb (hA x hx).2.1).trans_lt hbig)
      residue_ne_zero ((grid d).sub_mem hyl hxl) (sub_ne_zero.mpr hne) hlen
        ((residue_sub p y hyl x hxl).trans (sub_eq_zero.mpr e))
  have hS : ∀ y ∈ grid d, y ≠ 0 → ‖y‖ ^ 2 ≤ δ → y ∈ S :=
    fun y hy hne hb ↦ mem_erase.mpr ⟨hne, mem_integerBall.mpr ⟨hy, Real.le_sqrt_of_sq_le hb⟩⟩
  have havoid : ∀ y ∈ S, residue p y ≠ 0 := fun y hy ↦
    have ⟨hne, hb⟩ := mem_erase.mp hy
    have ⟨hyl, hyb⟩ := mem_integerBall.mp hb
    residue_ne_zero hyl hne (hyb.trans_lt hsmall)
  have ha : j * (2 * p * m) ≤ A.card :=
    (Nat.le_sub_of_add_le hn).trans (le_card_sdiff _ _)
  have hshort : 8 * S.card ≤ p := (Nat.mul_le_mul_left 8 card_erase_le).trans hs
  annulus_obstruction (K := ZMod p) (grid d) (residue p) (residue_sub p)
    hδ hj hk hkm hA (T := integerBall d (t / 2)) (fun _ hx ↦ mem_integerBall.mp hx)
    (fun _ hy hb ↦ mem_integerBall.mpr ⟨hy, hb⟩) hS hρ havoid
    (by simpa only [ZMod.card] using ha) (by simpa only [ZMod.card] using ht)
    (by simpa only [ZMod.card] using hu) (by simpa only [ZMod.card] using hshort)

end

end Circumradii

open Finset MeasureTheory Metric
open scoped Classical ENNReal

namespace Circumradii

noncomputable section

variable {d : ℕ}

private def tile (z : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' Set.univ.pi (fun i ↦ Set.Ico (z i - 1 / 2) (z i + 1 / 2))

private lemma tile_measure (z : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (tile z) ∧ volume (tile z) = 1 :=
  let A := Set.univ.pi (fun i ↦ Set.Ico (z i - 1 / 2) (z i + 1 / 2))
  have ha : MeasurableSet A := MeasurableSet.pi (Set.to_countable _) (fun _ _ ↦ measurableSet_Ico)
  have hp := PiLp.volume_preserving_ofLp (Fin d)
  ⟨ha.preimage hp.measurable, (hp.measure_preimage ha.nullMeasurableSet).trans
    (Real.volume_pi_Ico.trans (prod_eq_one fun i _ ↦ by
      rw [show z i + 1 / 2 - (z i - 1 / 2) = 1 by ring, ENNReal.ofReal_one]))⟩

private def nearest (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (⌊x i + 1 / 2⌋ : ℝ)

private lemma nearest_mem (x : EuclideanSpace ℝ (Fin d)) : x ∈ tile (nearest x) :=
  fun i _ ↦
    have h₁ := Int.floor_le (x i + 1 / 2)
    have h₂ := Int.lt_floor_add_one (x i + 1 / 2)
    show (⌊x i + 1 / 2⌋ : ℝ) - 1 / 2 ≤ x i ∧ x i < (⌊x i + 1 / 2⌋ : ℝ) + 1 / 2 from
      ⟨by linarith only [h₁], by linarith only [h₂]⟩

private lemma nearest_eq {x z : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hz : z ∈ integerBall d R) (hx : x ∈ tile z) : nearest x = z :=
  PiLp.ext fun i ↦
    let ⟨n, hn⟩ := (mem_integerBall.mp hz).1 i
    have h : z i - 1 / 2 ≤ x i ∧ x i < z i + 1 / 2 := hx i (Set.mem_univ _)
    have he : ⌊x i + 1 / 2⌋ = n := Int.floor_eq_iff.mpr
      ⟨by linarith only [h.1, hn], by linarith only [h.2, hn]⟩
    (congrArg (Int.cast : ℤ → ℝ) he).trans hn.symm

private lemma tile_bound {x z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tile z) :
    ‖x - z‖ ≤ √(d : ℝ) / 2 :=
  have hh : ∀ i : Fin d, (x - z) i ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun i ↦
    have h : z i - 1 / 2 ≤ x i ∧ x i < z i + 1 / 2 := hx i (Set.mem_univ _)
    have he : |x i - z i| ≤ (1 / 2 : ℝ) :=
      abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
    sq_le_sq.mpr (he.trans (le_abs_self _))
  have hsq : ‖x - z‖ ^ 2 ≤ (√(d : ℝ) / 2) ^ 2 :=
    calc
      _ = _ := EuclideanSpace.real_norm_sq_eq (x - z)
      _ ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := sum_le_sum fun i _ ↦ hh i
      _ = _ := by simp [mul_pow, Real.sq_sqrt, div_eq_mul_inv]
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Lattice point estimate from Section 2, with sharp cubical rounding error.
The proof uses disjoint half-open cubes of volume one. -/
theorem lattice_point_bounds {R : ℝ} (hR : √(d : ℝ) / 2 ≤ R) :
    let v := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (R - √(d : ℝ) / 2) ^ d * v ≤ (integerBall d R).card ∧
      ((integerBall d R).card : ℝ) ≤ (R + √(d : ℝ) / 2) ^ d * v :=
  let B := integerBall d R
  let h := √(d : ℝ) / 2
  let v := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  let A := ⋃ z ∈ B, tile z
  have hd : (B : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint tile := fun _ hx _ hy hne ↦
    Set.disjoint_left.mpr fun _ hu hv ↦ hne ((nearest_eq hx hu).symm.trans (nearest_eq hy hv))
  have ha : volume A = B.card :=
    (measure_biUnion_finset hd (fun z _ ↦ (tile_measure z).1)).trans
      ((sum_congr rfl (fun z _ ↦ (tile_measure z).2)).trans (by simp))
  have lower : closedBall 0 (R - h) ⊆ A := fun x hx ↦
    have hx' : ‖x‖ ≤ R - h := (dist_zero_right x).symm.trans_le (mem_closedBall.mp hx)
    have hmem : nearest x ∈ B :=
      mem_integerBall.mpr ⟨fun i ↦ ⟨⌊x i + 1 / 2⌋, rfl⟩,
        (norm_le_norm_add_norm_sub x (nearest x)).trans
          ((add_le_add hx' (tile_bound (nearest_mem x))).trans_eq (sub_add_cancel R h))⟩
    Set.mem_iUnion₂.mpr ⟨nearest x, hmem, nearest_mem x⟩
  have upper : A ⊆ closedBall 0 (R + h) := fun x hx ↦
    let ⟨z, hz, hx'⟩ := Set.mem_iUnion₂.mp hx
    have hu := (norm_le_norm_sub_add x z).trans
      (add_le_add (tile_bound hx') (mem_integerBall.mp hz).2)
    mem_closedBall.mpr ((dist_zero_right x).trans_le (hu.trans_eq (add_comm h R)))
  have scale (r : ℝ) (hr : 0 ≤ r) :
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) r) = r ^ d * v := by
    rw [Measure.addHaar_real_closedBall' volume _ hr, finrank_euclideanSpace_fin]
  have hpos : 0 ≤ h := by positivity
  have hl := ENNReal.toReal_mono (ENNReal.natCast_ne_top B.card)
    ((measure_mono lower).trans_eq ha)
  have hu := ENNReal.toReal_mono measure_closedBall_lt_top.ne
    (ha.symm.trans_le (measure_mono upper))
  ⟨(scale _ (sub_nonneg.mpr hR)).symm.trans_le (hl.trans_eq (ENNReal.toReal_natCast _)),
    (ENNReal.toReal_natCast _).symm.trans_le
      (hu.trans_eq (scale _ (add_nonneg (hpos.trans hR) hpos)))⟩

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
      ∀ n : ℕ, ForcesRainbow n k → m < n :=
  let h := √(d : ℝ) / 2
  let v := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  fun hr hR ht hs ha hb hc he ↦
    have hpos : 0 ≤ h := by positivity
    have hU : h ≤ √(R ^ 2 + t ^ 2) :=
      hR.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
    have h₁ : (j : ℝ) * (2 * p * m) + (integerBall d r).card ≤ ((integerBall d R).card : ℝ) :=
      (add_le_add_right (lattice_point_bounds hr).2 _).trans (ha.trans (lattice_point_bounds hR).1)
    have h₂ := hb.trans (lattice_point_bounds ht).1
    have h₃ : 64 * ((integerBall d √(R ^ 2 + t ^ 2)).card : ℝ) ≤ (p : ℝ) * k ^ 2 :=
      (mul_le_mul_of_nonneg_left (lattice_point_bounds hU).2 (by norm_num : (0 : ℝ) ≤ 64)).trans
        ((mul_assoc _ _ v).symm.trans_le hc)
    have h₄ : 8 * ((integerBall d √δ).card : ℝ) ≤ (p : ℝ) :=
      (mul_le_mul_of_nonneg_left (lattice_point_bounds hs).2 (by norm_num : (0 : ℝ) ≤ 8)).trans
        ((mul_assoc _ _ v).symm.trans_le he)
    integer_ball_obstruction (d := d) (hpos.trans hr) hδ hj hk hkm hw hsmall hbig
      (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃) (by exact_mod_cast h₄)

end

end Circumradii

namespace Circumradii

open Real MeasureTheory Metric Filter

private lemma dimension_square {d : ℕ} (hd : 64 ≤ d) : (d + 2) ^ 2 ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [pow_succ 2 d]
    nlinarith only [hd, ih]

/-- Choosing the largest admissible even dimension loses at most a factor four
in the upper bound on the `d`th root of `k²`. -/
theorem even_dimension {k : ℕ} (hk : 64 ^ 32 ≤ k) :
    ∃ m : ℕ, 32 ≤ m ∧ (2 * m) ^ m ≤ k ∧ k ^ 2 ≤ (4 * (2 * m)) ^ (2 * m) :=
  let P (i : ℕ) := (2 * i) ^ i ≤ k
  have h₀ : 32 ≤ k + 1 := by omega
  have h₁ : P 32 := hk
  let m := Nat.findGreatest P (k + 1)
  have hm : 32 ≤ m := Nat.le_findGreatest h₀ h₁
  let d := 2 * m
  have hd : 64 ≤ d := by omega
  have hlo : d ^ m ≤ k := Nat.findGreatest_spec h₀ h₁
  have hdk : d ≤ k :=
    calc
      d = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ m := pow_le_pow_right₀ (by omega) (by omega)
      _ ≤ k := hlo
  have hhi : k < (d + 2) ^ (m + 1) :=
    have hh : ¬ P (m + 1) :=
      Nat.findGreatest_is_greatest (show Nat.findGreatest P (k + 1) < m + 1 from
        Nat.lt_succ_self m) (by omega)
    (show 2 * (m + 1) = d + 2 by omega) ▸
      (show k < (2 * (m + 1)) ^ (m + 1) from lt_of_not_ge hh)
  have hupp : k ^ 2 ≤ (4 * d) ^ d :=
    calc
      _ ≤ ((d + 2) ^ (m + 1)) ^ 2 := Nat.pow_le_pow_left hhi.le _
      _ = (d + 2) ^ d * (d + 2) ^ 2 := by
        rw [← pow_mul, show (m + 1) * 2 = d + 2 by omega, pow_add]
      _ ≤ (2 * d) ^ d * 2 ^ d :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) d) (dimension_square hd)
      _ = (4 * d) ^ d := by rw [← mul_pow, show 2 * d * 2 = 4 * d by omega]
  ⟨m, hm, hlo, hupp⟩

private lemma dimension_growth {d : ℕ} (hd : 64 ≤ d) : 1200 * d ^ 2 ≤ 100 ^ d :=
  calc
    _ ≤ 50 ^ d * 2 ^ d :=
      Nat.mul_le_mul
        ((show 1200 ≤ 50 ^ 2 by norm_num).trans (Nat.pow_le_pow_right (by decide) (by omega)))
        ((Nat.pow_le_pow_left (Nat.le_add_right d 2) 2).trans (dimension_square hd))
    _ = _ := (mul_pow (50 : ℕ) 2 d).symm

private lemma log_dimension {d : ℕ} {k : ℝ} (hd : 64 ≤ d) (hk : 1 < k)
    (hlo : (d : ℝ) ^ d ≤ k ^ 2) (hhi : k ^ 2 ≤ (4 * (d : ℝ)) ^ d) :
    (d : ℝ) * log (log k) ≤ 4 * log k :=
  have hD : (64 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (d : ℝ) := by linarith only [hD]
  have hb : (d : ℝ) * log d ≤ 2 * log k := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hlo
  have hu : 2 * log k ≤ (d : ℝ) * log (4 * d) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hhi
  have ht : log (4 * (d : ℝ)) ≤ 2 * d :=
    calc
      _ ≤ log ((d : ℝ) ^ 2) := log_le_log (by positivity) (by nlinarith only [hD])
      _ = 2 * log d := by rw [Real.log_pow, Nat.cast_ofNat]
      _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos hpos]
  have hy : log k ≤ (d : ℝ) ^ 2 := by
    linarith only [hu, mul_le_mul_of_nonneg_left ht hpos.le]
  have hz : log (log k) ≤ 2 * log d := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using log_le_log (log_pos hk) hy
  by linarith only [hb, mul_le_mul_of_nonneg_left hz hpos.le]

/-- In even dimension the scaled unit ball volume has elementary exponential bounds. -/
theorem scaled_unit_volume {d m : ℕ} (hd : d = 2 * m) (hm : 1 ≤ m) :
    let v := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (2 : ℝ) ^ d ≤ (√(d : ℝ)) ^ d * v ∧ (√(d : ℝ)) ^ d * v ≤ (5 : ℝ) ^ d :=
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = 2 * m :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).trans hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hvol : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      π ^ m / (m.factorial : ℝ) := by
    rw [measureReal_def, InnerProductSpace.volume_closedBall_of_dim_even hdim]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ π ^ m / (m.factorial : ℝ))]
  have hs : (√(d : ℝ)) ^ d = (2 * (m : ℝ)) ^ m := by
    rw [hd, pow_mul, Real.sq_sqrt (by positivity)]
    norm_num
  have hv : (√(d : ℝ)) ^ d * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      (2 * (m : ℝ) * π) ^ m / m.factorial := by rw [hvol, hs, ← mul_div_assoc, ← mul_pow]
  have hmp : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfp : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hf : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hlow : (2 : ℝ) ^ d ≤ (2 * (m : ℝ) * π) ^ m / m.factorial :=
    (le_div_iff₀ hfp).mpr <| calc
      _ ≤ (2 : ℝ) ^ d * (m : ℝ) ^ m := mul_le_mul_of_nonneg_left hf (by positivity)
      _ = ((2 : ℝ) ^ 2 * m) ^ m := by rw [hd, pow_mul, ← mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by nlinarith only [hmp, pi_gt_three]) m
  have hsqrt : 1 ≤ √(2 * π * m) :=
    Real.one_le_sqrt.mpr (by nlinarith only [hmp, pi_gt_three])
  have hst : ((m : ℝ) / exp 1) ^ m ≤ m.factorial :=
    (le_mul_of_one_le_left (by positivity) hsqrt).trans (Stirling.le_factorial_stirling m)
  have hfac : 2 * (m : ℝ) * π ≤ (5 : ℝ) ^ 2 * (m / exp 1) :=
    calc
      _ ≤ 2 * (m : ℝ) * 4 := mul_le_mul_of_nonneg_left pi_lt_four.le (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc, le_div_iff₀ (exp_pos 1)]
        nlinarith only [hmp, exp_one_lt_three]
  have hupp : (2 * (m : ℝ) * π) ^ m / m.factorial ≤ (5 : ℝ) ^ d :=
    (div_le_iff₀ hfp).mpr <| calc
      _ ≤ ((5 : ℝ) ^ 2 * (m / exp 1)) ^ m := pow_le_pow_left₀ (by positivity) hfac m
      _ = (5 : ℝ) ^ d * (m / exp 1) ^ m := by rw [mul_pow, hd, pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hst (by positivity)
  ⟨hlow.trans_eq hv.symm, hv.trans_le hupp⟩

/-- A scaled radius in a fixed linear range giving the prescribed volume. -/
theorem choose_radius {d : ℕ} {k p v : ℝ} (hd : 64 ≤ d)
    (hl : (d : ℝ) ^ d ≤ k ^ 2) (hu : k ^ 2 ≤ (4 * (d : ℝ)) ^ d)
    (hp : (100 : ℝ) ^ d ≤ p) (hp' : p ≤ 2 * 100 ^ d)
    (hv : (2 : ℝ) ^ d ≤ (√(d : ℝ)) ^ d * v) (hv' : (√(d : ℝ)) ^ d * v ≤ 5 ^ d) :
    ∃ z : ℝ, 10 * d ≤ z ∧ z ≤ 400 * d ∧ (z * √(d : ℝ)) ^ d * v = p * k ^ 2 / 10000000 :=
  let w := (√(d : ℝ)) ^ d * v
  let A : ℝ := p * k ^ 2 / 10000000
  have hpp : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hw : 1 ≤ w := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hv
  have hwp : 0 < w := zero_lt_one.trans_le hw
  have hAp : 0 ≤ A := by unfold A; positivity
  let z : ℝ := (A / w) ^ ((d : ℝ)⁻¹)
  have hz : 0 ≤ z := Real.rpow_nonneg (div_nonneg hAp hwp.le) _
  have hn : d ≠ 0 := by omega
  have hpow : z ^ d = A / w := Real.rpow_inv_natCast_pow (div_nonneg hAp hwp.le) hn
  have hbig : (10000000 : ℝ) ≤ 2 ^ d :=
    (show (10000000 : ℝ) ≤ 2 ^ 64 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hd)
  have hlow : (10 * (d : ℝ)) ^ d * w ≤ A :=
    (le_div_iff₀' (by norm_num : (0 : ℝ) < 10000000)).mpr <| calc
      _ ≤ (2 : ℝ) ^ d * ((10 * (d : ℝ)) ^ d * 5 ^ d) :=
        mul_le_mul hbig (mul_le_mul_of_nonneg_left hv' (by positivity))
          (mul_nonneg (by positivity) hwp.le) (by positivity)
      _ = 100 ^ d * (d : ℝ) ^ d := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        ring
      _ ≤ p * k ^ 2 := mul_le_mul hp hl (by positivity) hpp.le
  have hupp : A ≤ (400 * (d : ℝ)) ^ d :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 10000000)).mpr <| calc
      _ ≤ 2 * 100 ^ d * (4 * (d : ℝ)) ^ d :=
        mul_le_mul hp' hu (sq_nonneg k) (by positivity)
      _ = 2 * (400 * (d : ℝ)) ^ d := by
        rw [mul_assoc, ← mul_pow]
        ring
      _ ≤ _ := by linarith only [show 0 ≤ (400 * (d : ℝ)) ^ d by positivity]
  have hz₁ : 10 * d ≤ z := le_of_pow_le_pow_left₀ hn hz
    (((le_div_iff₀ hwp).mpr hlow).trans_eq hpow.symm)
  have hz₂ : z ≤ 400 * d := le_of_pow_le_pow_left₀ hn (by positivity)
    (hpow.trans_le ((div_le_self hAp hw).trans hupp))
  have hz₃ : (z * √(d : ℝ)) ^ d * v = A := by
    rw [mul_pow, mul_assoc, hpow, show (√(d : ℝ)) ^ d * v = w from rfl,
      div_mul_cancel₀ _ hwp.ne']
  ⟨z, hz₁, hz₂, hz₃⟩

private lemma shell_width {D z R : ℝ} (hd : 64 ≤ D) (hz : 10 * D ≤ z)
    (hz' : z ≤ 400 * D) (hR : R ^ 2 = z ^ 2 * D) :
    R ^ 2 < (R * (1 - 2 / D)) ^ 2 + 1000000 * D * D :=
  have hdp : 0 < D := by linarith only [hd]
  have hzp : 0 ≤ z := by linarith only [hd, hz]
  have hsq : 4 * z ^ 2 < 1000000 * D * D := by
    nlinarith only [hd, pow_le_pow_left₀ hzp hz' 2]
  have he : 2 * R * (R * (2 / D)) = 4 * z ^ 2 := by
    field_simp
    linarith only [hR]
  by linarith only [he, hsq, sq_nonneg (R * (2 / D))]

private lemma enlarged_radius {D z R : ℝ} (hd : 64 ≤ D) (hRp : 0 ≤ R)
    (hR : R ^ 2 = z ^ 2 * D) :
    √(R ^ 2 + (4 * z) ^ 2) ≤ (1 + 8 / D) * R :=
  have hdp : 0 < D := by linarith only [hd]
  have he : 2 * R * (8 / D * R) = (4 * z) ^ 2 := by
    field_simp
    linarith only [hR]
  Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [he, sq_nonneg (8 / D * R)]⟩

private lemma radius_separation {d : ℕ} {z p : ℝ} (hd : 64 ≤ d) (hz : 10 * d ≤ z)
    (hz' : z ≤ 400 * d) (hp : (100 : ℝ) ^ d < p) :
    let s := √(d : ℝ)
    let R := z * s
    let u := √(R ^ 2 + (4 * z) ^ 2)
    s < p ∧ u + R < p ∧ s ≤ z ∧ 4 * (d : ℝ) * (s / 2) ≤ R ∧
      u + s / 2 ≤ (1 + 9 / d) * R :=
  let s := √(d : ℝ)
  let R := z * s
  let u := √(R ^ 2 + (4 * z) ^ 2)
  have hD : (64 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : 0 < (d : ℝ) := by linarith only [hD]
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsd : s ≤ d :=
    Real.sqrt_le_iff.mpr ⟨hdp.le, by nlinarith only [hD]⟩
  have hzp : 0 ≤ z := by linarith only [hz, hD]
  have hRp : 0 ≤ R := mul_nonneg hzp hs
  have hR : R ^ 2 = z ^ 2 * (d : ℝ) := by
    rw [show R = z * s from rfl, mul_pow, Real.sq_sqrt hdp.le]
  have hu : u ≤ (1 + 8 / (d : ℝ)) * R := enlarged_radius hD hRp hR
  have h2 : u ≤ 2 * R := hu.trans (mul_le_mul_of_nonneg_right
    (by rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hdp]; linarith only [hD]) hRp)
  have hRs : R ≤ 400 * (d : ℝ) ^ 2 :=
    (mul_le_mul hz' hsd hs (by positivity)).trans_eq (by ring)
  have hbig : 1200 * (d : ℝ) ^ 2 < p :=
    (show 1200 * (d : ℝ) ^ 2 ≤ 100 ^ d by exact_mod_cast dimension_growth hd).trans_lt hp
  have hsep : s < p := by nlinarith only [hsd, hbig, hD]
  have hsep' : u + R < p := by linarith only [h2, hRs, hbig]
  have hsz : s ≤ z := by linarith only [hsd, hz, hD]
  have hw : 4 * (d : ℝ) * (s / 2) ≤ R :=
    calc
      _ = 2 * (d : ℝ) * s := by ring
      _ ≤ z * s := mul_le_mul_of_nonneg_right (by linarith only [hz, hD]) hs
  have hhalf : s / 2 ≤ (1 / (d : ℝ)) * R := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hdp]
    linarith only [hw, hRp]
  have hub : u + s / 2 ≤ (1 + 9 / (d : ℝ)) * R :=
    (add_le_add hu hhalf).trans_eq (by ring)
  ⟨hsep, hsep', hsz, hw, hub⟩

private lemma shell_powers {d : ℕ} {R h : ℝ} (hd : 64 ≤ d) (hh : 0 ≤ h)
    (hR : 4 * (d : ℝ) * h ≤ R) :
    let r := R * (1 - 2 / d)
    h ≤ r ∧ h ≤ R ∧ (r + h) ^ d ≤ 1 / 2 * R ^ d ∧ 3 / 4 * R ^ d ≤ (R - h) ^ d :=
  have hD : (64 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : 0 < (d : ℝ) := by linarith only [hD]
  have hRp : 0 ≤ R := (show 0 ≤ 4 * (d : ℝ) * h by positivity).trans hR
  have hfrac : (1 : ℝ) / d ≤ 1 / 4 := by
    rw [div_le_iff₀ hdp]
    linarith only [hD]
  have hsmall : h ≤ R * (1 / (d : ℝ)) / 4 := by
    rw [le_div_iff₀ (by norm_num), ← mul_div_assoc, mul_one, le_div_iff₀ hdp]
    linarith only [hR]
  have hsmall' : R * (1 / (d : ℝ)) ≤ R * (1 / 4) :=
    mul_le_mul_of_nonneg_left hfrac hRp
  have hr : h ≤ R * (1 - 2 / (d : ℝ)) := by
    rw [show 2 / (d : ℝ) = 2 * (1 / d) by ring]
    linarith only [hsmall, hsmall', hh]
  have hR' : h ≤ R := by linarith only [hsmall, hsmall', hh]
  have hinner : (1 - 1 / (d : ℝ)) ^ d ≤ 1 / 2 :=
    (one_sub_div_pow_le_exp_neg (show (1 : ℝ) ≤ d by linarith only [hD])).trans <| by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [exp_one_gt_d9])
  have hbound : R * (1 - 2 / (d : ℝ)) + h ≤ (1 - 1 / d) * R := by
    rw [show 2 / (d : ℝ) = 2 * (1 / d) by ring]
    linarith only [hh, hsmall]
  have hinside : (R * (1 - 2 / (d : ℝ)) + h) ^ d ≤ 1 / 2 * R ^ d :=
    calc
      _ ≤ ((1 - 1 / (d : ℝ)) * R) ^ d :=
        pow_le_pow_left₀ (add_nonneg (hh.trans hr) hh) hbound d
      _ ≤ _ := (mul_pow _ _ d).trans_le (mul_le_mul_of_nonneg_right hinner (by positivity))
  have houter : 3 / 4 ≤ (1 + -(1 / (d : ℝ) / 4)) ^ d :=
    calc
      _ = 1 + (d : ℝ) * -(1 / d / 4) := by field_simp; ring
      _ ≤ _ := one_add_mul_le_pow (by linarith only [hfrac]) d
  have houtside : 3 / 4 * R ^ d ≤ (R - h) ^ d :=
    calc
      _ ≤ (1 + -(1 / (d : ℝ) / 4)) ^ d * R ^ d :=
        mul_le_mul_of_nonneg_right houter (by positivity)
      _ = ((1 + -(1 / (d : ℝ) / 4)) * R) ^ d := (mul_pow _ _ d).symm
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith only [hfrac]) hRp)
        (by linarith only [hsmall]) d
  ⟨hr, hR', hinside, houtside⟩

private lemma enlarged_volume {d : ℕ} {R h u v p k : ℝ} (hd : 64 ≤ d)
    (hu : 0 ≤ u + h) (hb : u + h ≤ (1 + 9 / d) * R)
    (hv : 0 ≤ v) (hvol : R ^ d * v = p * k ^ 2 / 10000000) :
    64 * (u + h) ^ d * v ≤ p * k ^ 2 :=
  have hD : (64 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : 0 < (d : ℝ) := by linarith only [hD]
  have hRp : 0 ≤ R := nonneg_of_mul_nonneg_right (hu.trans hb) (by positivity)
  have hpow : (1 + 9 / (d : ℝ)) ^ d ≤ 3 ^ 9 :=
    calc
      _ ≤ exp (9 / (d : ℝ)) ^ d := pow_le_pow_left₀ (by positivity)
        ((add_comm _ _).trans_le (add_one_le_exp _)) d
      _ = exp 1 ^ 9 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_div_cancel₀ _ hdp.ne']
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le _
  calc
    _ ≤ 64 * ((1 + 9 / (d : ℝ)) * R) ^ d * v :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hb d) (by norm_num)) hv
    _ = 64 * (1 + 9 / (d : ℝ)) ^ d * (R ^ d * v) := by rw [mul_pow]; ring
    _ ≤ 64 * 3 ^ 9 * (R ^ d * v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
    _ ≤ _ := by linarith only [hvol, show 0 ≤ R ^ d * v by positivity]

private lemma short_volume {d : ℕ} {s v p : ℝ} (hd : 64 ≤ d)
    (hv : s ^ d * v ≤ 5 ^ d) (hp : (100 : ℝ) ^ d ≤ p) :
    8 * (s + s / 2) ^ d * v ≤ p :=
  have h8 : (8 : ℝ) ≤ 8 ^ d :=
    (pow_one (8 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  calc
    _ = 8 * (3 / 2 : ℝ) ^ d * (s ^ d * v) := by
      rw [show s + s / 2 = 3 / 2 * s by ring, mul_pow]
      ring
    _ ≤ (8 : ℝ) ^ d * (3 / 2 : ℝ) ^ d * 5 ^ d :=
      (mul_le_mul_of_nonneg_left hv (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (by positivity))
          (by positivity))
    _ = (8 * (3 / 2) * (5 : ℝ)) ^ d := by rw [← mul_pow, ← mul_pow]
    _ ≤ 100 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    _ ≤ p := hp

private lemma shift_volume {d : ℕ} {s z v p k : ℝ} (hd : 64 ≤ d) (hs : 0 ≤ s)
    (hz : s ≤ z) (hk : 0 < k) (hsk : s ^ d ≤ k)
    (hv : 0 ≤ v) (hvol : (z * s) ^ d * v = p * k ^ 2 / 10000000) :
    p * k ≤ (4 * z / 2 - s / 2) ^ d * v :=
  have hzp := hs.trans hz
  have hpow : (10000000 : ℝ) ≤ (3 / 2 : ℝ) ^ d :=
    (show (10000000 : ℝ) ≤ (3 / 2 : ℝ) ^ 64 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) hd)
  have hshift : (3 / 2 : ℝ) * z ≤ 4 * z / 2 - s / 2 := by linarith only [hz]
  (mul_le_mul_iff_left₀ hk).mp <| calc
    _ = 10000000 * ((z * s) ^ d * v) := by rw [hvol]; ring
    _ ≤ (3 / 2 : ℝ) ^ d * ((z * s) ^ d * v) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = ((3 / 2 : ℝ) * z) ^ d * v * s ^ d := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hshift d) hv)
      hsk (by positivity) (mul_nonneg
        (pow_nonneg (le_trans (by positivity) hshift) d) hv)

private lemma annulus_volume {d : ℕ} {h r R v p k M : ℝ} (hd : 64 ≤ d)
    (hin : (r + h) ^ d ≤ 1 / 2 * R ^ d) (hout : 3 / 4 * R ^ d ≤ (R - h) ^ d)
    (hM : M ≤ k ^ 2 / (80000000000000 * d)) (hp : 0 ≤ p)
    (hv : 0 ≤ v) (hvol : R ^ d * v = p * k ^ 2 / 10000000) :
    1000000 * (d : ℝ) * (2 * p * M) + (r + h) ^ d * v ≤ (R - h) ^ d * v :=
  have hdp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hcount := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hM) hp
  by linarith only [hcount, hvol, mul_le_mul_of_nonneg_right hin hv,
    mul_le_mul_of_nonneg_right hout hv]

private lemma floor_estimate {d k : ℕ} (hd : 64 ≤ d) (hk : 8 ≤ k) (hl : d ^ 9 ≤ k)
    (hlog : (d : ℝ) * log (log k) ≤ 4 * log k) :
    let M := ⌊(k : ℝ) ^ 2 / (80000000000000 * d)⌋₊
    k ≤ M ∧ 1 / 640000000000000 * (k : ℝ) ^ 2 * log (log k) / log k ≤ M :=
  have hdp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hkp : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hbig : (80000000000000 : ℕ) * d ≤ k :=
    calc
      _ ≤ d ^ 8 * d := Nat.mul_le_mul_right d
        ((show 80000000000000 ≤ (64 : ℕ) ^ 8 by norm_num).trans (Nat.pow_le_pow_left hd 8))
      _ = d ^ 9 := (pow_succ d 8).symm
      _ ≤ k := hl
  have hbig' : 80000000000000 * (d : ℝ) ≤ k := by exact_mod_cast hbig
  let A : ℝ := (k : ℝ) ^ 2 / (80000000000000 * d)
  have hM : k ≤ ⌊A⌋₊ := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left hbig' (Nat.cast_nonneg k)).trans_eq (sq _).symm))
  have hM₁ : (1 : ℝ) ≤ ⌊A⌋₊ := by exact_mod_cast (show 1 ≤ ⌊A⌋₊ by omega)
  have hhalf : A / 2 ≤ ⌊A⌋₊ := by linarith only [Nat.lt_floor_add_one A, hM₁]
  have hratio : log (log k) / log k ≤ 4 / (d : ℝ) :=
    (div_le_div_iff₀ (Real.log_pos hkp) hdp).mpr ((mul_comm _ _).trans_le hlog)
  have htarget : 1 / 640000000000000 * (k : ℝ) ^ 2 * log (log k) / log k ≤ A / 2 :=
    calc
      _ = 1 / 640000000000000 * (k : ℝ) ^ 2 * (log (log k) / log k) := mul_div_assoc _ _ _
      _ ≤ 1 / 640000000000000 * (k : ℝ) ^ 2 * (4 / d) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = A / 2 := by unfold A; ring
  ⟨hM, htarget.trans hhalf⟩

/-- Every integer `k ≥ 64 ^ 32` admits a large planar set in general position
in which each `k`-subset contains a parallelogram and has a repeated circumradius. -/
theorem explicit_obstruction {k : ℕ} (hk : 64 ^ 32 ≤ k) :
    ∃ Q : Finset Plane, Obstruction Q k ∧
      1 / 640000000000000 * (k : ℝ) ^ 2 * log (log k) / log k ≤ Q.card :=
  let ⟨m, hm, hmk, hup⟩ := even_dimension hk
  let d := 2 * m
  have hd : 64 ≤ d := by omega
  have hD : (64 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : 0 < (d : ℝ) := by linarith only [hD]
  have h8 : 8 ≤ k := by omega
  have hkp : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have h9 : d ^ 9 ≤ k :=
    (Nat.pow_le_pow_right (by omega : 0 < d) (by omega : 9 ≤ m)).trans hmk
  have hlo : d ^ d ≤ k ^ 2 :=
    calc
      _ = (d ^ m) ^ 2 := by rw [← pow_mul, show m * 2 = d by omega]
      _ ≤ _ := Nat.pow_le_pow_left hmk 2
  have hl : (d : ℝ) ^ d ≤ (k : ℝ) ^ 2 := by exact_mod_cast hlo
  have hu : (k : ℝ) ^ 2 ≤ (4 * (d : ℝ)) ^ d := by exact_mod_cast hup
  let M := ⌊(k : ℝ) ^ 2 / (80000000000000 * d)⌋₊
  have hM := floor_estimate hd h8 h9 (log_dimension hd hkp hl hu)
  have hM' : (M : ℝ) ≤ (k : ℝ) ^ 2 / (80000000000000 * d) := Nat.floor_le (by positivity)
  let ⟨p, hp, hp₁, hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul (100 ^ d) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  have hpl : (100 : ℝ) ^ d < p := by exact_mod_cast hp₁
  have hpu : (p : ℝ) ≤ 2 * 100 ^ d := by exact_mod_cast hp₂
  let v := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hv := scaled_unit_volume (show d = 2 * m from rfl) (by omega)
  have hvp : 0 ≤ v := ENNReal.toReal_nonneg
  let ⟨z, hz, hz', hvol⟩ := choose_radius hd hl hu hpl.le hpu hv.1 hv.2
  let s := √(d : ℝ)
  let R := z * s
  let r := R * (1 - 2 / (d : ℝ))
  let t := 4 * z
  let j := 1000000 * d
  have hj : 0 < j := by omega
  have hj' : (j : ℝ) = 1000000 * d := by unfold j; norm_cast
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsk : s ^ d ≤ (k : ℝ) :=
    calc
      s ^ d = (s ^ 2) ^ m := pow_mul s 2 m
      _ = (d : ℝ) ^ m := by rw [Real.sq_sqrt hdp.le]
      _ ≤ k := by exact_mod_cast hmk
  have hR : R ^ 2 = z ^ 2 * (d : ℝ) := (mul_pow z s 2).trans
    (congrArg (z ^ 2 * ·) (Real.sq_sqrt hdp.le))
  let ⟨hsmall, hbig, hsz, hw, hub⟩ := radius_separation hd hz hz' hpl
  let ⟨hr, hR', hin, hout⟩ :=
    shell_powers hd (show 0 ≤ s / 2 by positivity) hw
  have hwidth : R ^ 2 < r ^ 2 + j * (d : ℝ) := by
    rw [hj']
    exact shell_width hD hz hz' hR
  have ht : s / 2 ≤ t / 2 := by unfold t; linarith only [hs, hsz]
  have hδ : s / 2 ≤ s := by linarith only [hs]
  have ha : (j : ℝ) * (2 * p * M) + (r + s / 2) ^ d * v ≤ (R - s / 2) ^ d * v := by
    rw [hj']
    exact annulus_volume hd hin hout hM' (Nat.cast_nonneg p) hvp hvol
  have hb := shift_volume hd hs hsz (zero_lt_one.trans hkp) hsk hvp hvol
  have hc := enlarged_volume hd (by positivity) hub hvp hvol
  have he := short_volume hd hv.2 hpl.le
  let ⟨Q, hQ, hob⟩ := (volume_obstruction (d := d) (p := p) (j := j) (m := M)
    (R := R) (r := r) (t := t) hdp hj h8 hM.1 hwidth hsmall hbig
    hr hR' ht hδ ha hb hc he).1
  ⟨Q, hob, hM.2.trans (Nat.cast_le.mpr hQ)⟩

/-- The explicit lower bound holds for every forcing size, hence also for
the least one whenever the threshold is defined. -/
theorem explicit_lower_bound {k n : ℕ} (hk : 64 ^ 32 ≤ k) (hn : ForcesRainbow n k) :
    1 / 640000000000000 * (k : ℝ) ^ 2 * log (log k) / log k < n :=
  let ⟨_, hob, hQ⟩ := explicit_obstruction hk
  hQ.trans_lt (Nat.cast_lt.mpr (threshold_gt hob hn))

/-- The general lower bound for distinct circumradii. Both logarithms are natural. -/
theorem asymptotic_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ForcesRainbow n k →
      c * (k : ℝ) ^ 2 * log (log k) / log k ≤ n :=
  ⟨1 / 640000000000000, by norm_num,
    (eventually_ge_atTop (64 ^ 32)).mono fun _ hk _ hn ↦ (explicit_lower_bound hk hn).le⟩

end Circumradii
