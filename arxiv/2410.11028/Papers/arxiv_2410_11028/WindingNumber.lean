module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Maya Sankar,
"Abelian groups without 3-chromatic Cayley graphs",
arXiv:2410.11028, https://arxiv.org/abs/2410.11028.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2410_11028.CayleyFundamentalGroup

/-!
# Discrete Winding Number of Closed Walks on 3-Colored Graphs

This module formalizes Section 3.3 of Mike Krebs and Maya Sankar,
*"Abelian groups without 3-chromatic Cayley graphs"* (`arXiv:2410.11028`):

* Conversion between `X.Coloring (Fin 3)` and `X.Coloring (ZMod 3)`, and the induced graph
  homomorphism `X →g addCayley ({1, -1} : Set (ZMod 3))`.
* The discrete winding number `walkWinding c p` of a closed walk `p` with respect to a proper
  `ZMod 3`-coloring `c`, together with its characterization via positive minus negative color-step
  counts (`3 * walkWinding c p = walkStepSum c p`).
* Homotopy invariance of `walkWinding` (`WalkHomotopic.walkWinding_eq`), the induced group
  homomorphism `windingHom c v₀ : DiscreteFundamentalGroup X v₀ →* Multiplicative ℤ`, the
  isomorphism `π₁(Cay(ℤ/3ℤ, {±1}), v₀) ≃* Multiplicative ℤ`, functorial pushforward compatibility,
  and oddness of `walkWinding c p` when `Odd p.length`.

## Main declarations

* `Papers.arxiv_2410_11028.coloringFinThreeToZModThree`: converts `X.Coloring (Fin 3)` to
  `X.Coloring (ZMod 3)`.
* `Papers.arxiv_2410_11028.coloringToCayleyZModThreeHom`: graph homomorphism `X →g K₃`.
* `Papers.arxiv_2410_11028.edgeStepSign`: signed step increment (`±1`) along an edge.
* `Papers.arxiv_2410_11028.walkStepSum`: net step sum `a - b` along a walk.
* `Papers.arxiv_2410_11028.walkWinding`: discrete winding number `wind(W, c) ∈ ℤ`.
* `Papers.arxiv_2410_11028.WalkHomotopic.walkWinding_eq`: homotopy invariance of `walkWinding`.
* `Papers.arxiv_2410_11028.windingHom`: induced homomorphism `π₁(X, v₀) →* Multiplicative ℤ`.
* `Papers.arxiv_2410_11028.discreteFundamentalGroupCayleyZModThreeMulEquiv`:
  `π₁(Cay(ℤ/3ℤ, {±1}), v₀) ≃* Multiplicative ℤ`.
* `Papers.arxiv_2410_11028.discreteFundamentalGroupMap_coloring_eq_windingHom`: compatibility of
  pushforward `c_*` with `windingHom`.
* `Papers.arxiv_2410_11028.odd_walkWinding_of_odd_length`: odd closed walks have odd winding
  number.

## Source correspondence

* `def:wind` (`revision-to-main.tex:311`):
  `edgeStepSign`, `walkStepSum`, `three_dvd_walkStepSum_loop`, `walkWinding`,
  `three_mul_walkWinding`.
* `prop:winding-homotopy` (`revision-to-main.tex:319`):
  `WalkHomotopic.walkWinding_eq`.
* `remark:pushforward` (`revision-to-main.tex:333`):
  `windingHom`, `discreteFundamentalGroupCayleyZModThreeMulEquiv`,
  `discreteFundamentalGroupMap_coloring_eq_windingHom`.

## Formalization notes

None.
-/

public section

noncomputable section

open Set SimpleGraph

universe u

namespace Papers.arxiv_2410_11028

open scoped Pointwise

section WindingNumber

variable {V : Type u} {X : SimpleGraph V}

/-- Convert a proper `3`-coloring `X.Coloring (Fin 3)` into a proper `ZMod 3`-coloring
`X.Coloring (ZMod 3)`. -/
def coloringFinThreeToZModThree (c : X.Coloring (Fin 3)) : X.Coloring (ZMod 3) :=
  Coloring.mk (fun v ↦ (c v : ℕ)) fun {u v} hadj heq ↦ by
    have hlt_u : (c u : ℕ) < 3 := (c u).2
    have hlt_v : (c v : ℕ) < 3 := (c v).2
    have hmod : (c u : ℕ) % 3 = (c v : ℕ) % 3 := by
      have := congr_arg ZMod.val heq
      simpa [ZMod.val_natCast] using this
    rw [Nat.mod_eq_of_lt hlt_u, Nat.mod_eq_of_lt hlt_v] at hmod
    exact c.valid hadj (Fin.ext hmod)

/-- Graph homomorphism `X →g addCayley ({1, -1} : Set (ZMod 3))` induced by a proper `ZMod 3`
coloring `c : X.Coloring (ZMod 3)`. -/
def coloringToCayleyZModThreeHom (c : X.Coloring (ZMod 3)) :
    X →g addCayley ({1, -1} : Set (ZMod 3)) where
  toFun := c
  map_rel' {u v} hadj := by
    have hne : c u ≠ c v := c.valid hadj
    rw [addCayley_adj]
    refine ⟨hne, ?_⟩
    have hdiff_ne : -c u + c v ≠ 0 := fun h0 ↦ hne (neg_add_eq_zero.mp h0)
    have hcases : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ z = -1 := by decide
    rcases hcases (-c u + c v) hdiff_ne with h1 | hm1
    · exact Or.inl (by simp [h1])
    · exact Or.inl (by simp [hm1])

@[simp]
theorem coloringToCayleyZModThreeHom_apply (c : X.Coloring (ZMod 3)) (v : V) :
    coloringToCayleyZModThreeHom c v = c v := by
  rfl

/-- Signed step increment (`+1` if `c v - c u = 1`, `-1` if `c v - c u = -1`) along an oriented edge
`(u, v)` of `X` under a proper `ZMod 3`-coloring `c`. -/
def edgeStepSign (c : X.Coloring (ZMod 3)) {u v : V} (_hadj : X.Adj u v) : ℤ :=
  if c v - c u = 1 then 1 else -1

/-- Raw signed step sum `a - b` along a walk `p : X.Walk u v` under `c : X.Coloring (ZMod 3)`. -/
def walkStepSum (c : X.Coloring (ZMod 3)) : ∀ {u v : V}, X.Walk u v → ℤ
  | _, _, .nil => 0
  | _, _, .cons hadj p => edgeStepSign c hadj + walkStepSum c p

@[simp]
theorem walkStepSum_nil (c : X.Coloring (ZMod 3)) (u : V) :
    walkStepSum c (.nil : X.Walk u u) = 0 := by
  rfl

@[simp]
theorem walkStepSum_cons (c : X.Coloring (ZMod 3)) {u v w : V} (hadj : X.Adj u v)
    (p : X.Walk v w) :
    walkStepSum c (.cons hadj p) = edgeStepSign c hadj + walkStepSum c p := by
  rfl

theorem walkStepSum_append (c : X.Coloring (ZMod 3)) :
    ∀ {u v w : V} (p : X.Walk u v) (q : X.Walk v w),
      walkStepSum c (p.append q) = walkStepSum c p + walkStepSum c q
  | _, _, _, .nil, _ => by simp
  | _, _, _, .cons hadj p, q => by
    rw [Walk.cons_append, walkStepSum_cons, walkStepSum_cons, walkStepSum_append c p q, add_assoc]

private theorem zmodThree_sign_cast :
    ∀ a b : ZMod 3, a ≠ b → ((if b - a = 1 then (1 : ℤ) else -1 : ℤ) : ZMod 3) = b - a := by
  decide

theorem cast_walkStepSum_eq_sub (c : X.Coloring (ZMod 3)) :
    ∀ {u v : V} (p : X.Walk u v), (walkStepSum c p : ZMod 3) = c v - c u
  | _, _, .nil => by simp
  | u, w, @Walk.cons _ _ _ v _ hadj p => by
    rw [walkStepSum_cons, Int.cast_add, edgeStepSign,
      zmodThree_sign_cast (c u) (c v) (c.valid hadj), cast_walkStepSum_eq_sub c p]
    abel

theorem three_dvd_walkStepSum_loop (c : X.Coloring (ZMod 3)) {v₀ : V} (p : X.Walk v₀ v₀) :
    (3 : ℤ) ∣ walkStepSum c p := by
  have hz : (walkStepSum c p : ZMod 3) = 0 := by
    rw [cast_walkStepSum_eq_sub, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (walkStepSum c p) 3).mp hz

/-- The **discrete winding number** `wind(W, c) = walkStepSum c W / 3` of a closed walk `W` in `X`
with respect to a proper `3`-coloring `c : X.Coloring (ZMod 3)`. -/
def walkWinding (c : X.Coloring (ZMod 3)) {v₀ : V} (p : X.Walk v₀ v₀) : ℤ :=
  walkStepSum c p / 3

theorem three_mul_walkWinding (c : X.Coloring (ZMod 3)) {v₀ : V} (p : X.Walk v₀ v₀) :
    3 * walkWinding c p = walkStepSum c p :=
  Int.mul_ediv_cancel' (three_dvd_walkStepSum_loop c p)

@[simp]
theorem walkWinding_nil (c : X.Coloring (ZMod 3)) (v₀ : V) :
    walkWinding c (.nil : X.Walk v₀ v₀) = 0 := by
  rfl

theorem walkWinding_append (c : X.Coloring (ZMod 3)) {v₀ : V} (p q : X.Walk v₀ v₀) :
    walkWinding c (p.append q) = walkWinding c p + walkWinding c q := by
  have h1 := three_mul_walkWinding c (p.append q)
  have h2 := three_mul_walkWinding c p
  have h3 := three_mul_walkWinding c q
  rw [walkStepSum_append] at h1
  omega

private theorem zmodThree_sign_sub :
    ∀ ca cb cb' cc : ZMod 3, ca ≠ cb → cb ≠ cc → ca ≠ cb' → cb' ≠ cc →
      (if cb - ca = 1 then (1 : ℤ) else -1) + (if cc - cb = 1 then 1 else -1) =
        (if cb' - ca = 1 then 1 else -1) + (if cc - cb' = 1 then 1 else -1) := by
  decide

private theorem zmodThree_sign_spur :
    ∀ ca cw : ZMod 3, ca ≠ cw →
      (if cw - ca = 1 then (1 : ℤ) else -1) + (if ca - cw = 1 then 1 else -1) = 0 := by
  decide

private theorem WalkHomotopyStep.walkStepSum_eq (c : X.Coloring (ZMod 3)) {u v : V}
    {p q : X.Walk u v} (h : WalkHomotopyStep X p q) :
    walkStepSum c p = walkStepSum c q := by
  induction h with
  | @sub a b b' d _ hab hbd hab' hb'd r =>
    simp only [walkStepSum_cons, edgeStepSign, ← add_assoc]
    congr 1
    exact zmodThree_sign_sub (c a) (c b) (c b') (c d)
      (c.valid hab) (c.valid hbd) (c.valid hab') (c.valid hb'd)
  | @ins a w _ haw r =>
    simp only [walkStepSum_cons, edgeStepSign, ← add_assoc]
    rw [zmodThree_sign_spur (c a) (c w) (c.valid haw), zero_add]
  | @del a w _ haw r =>
    simp only [walkStepSum_cons, edgeStepSign, ← add_assoc]
    rw [zmodThree_sign_spur (c a) (c w) (c.valid haw), zero_add]
  | cons_left hab _ ih =>
    simp only [walkStepSum_cons, ih]

theorem WalkHomotopic.walkStepSum_eq (c : X.Coloring (ZMod 3)) {u v : V}
    {p q : X.Walk u v} (h : WalkHomotopic X p q) :
    walkStepSum c p = walkStepSum c q := by
  rw [walkHomotopic_iff] at h
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hstep.walkStepSum_eq c)

/-- **Homotopy invariance of the discrete winding number**: if `p` and `q` are homotopy-equivalent
closed walks in `X`, then `walkWinding c p = walkWinding c q`. -/
theorem WalkHomotopic.walkWinding_eq (c : X.Coloring (ZMod 3)) {v₀ : V}
    {p q : X.Walk v₀ v₀} (h : WalkHomotopic X p q) :
    walkWinding c p = walkWinding c q := by
  rw [walkWinding, walkWinding, h.walkStepSum_eq c]

/-- Group homomorphism `wind(-, c) : DiscreteFundamentalGroup X v₀ →* Multiplicative ℤ` induced by
`walkWinding c`. -/
def windingHom (c : X.Coloring (ZMod 3)) (v₀ : V) :
    DiscreteFundamentalGroup X v₀ →* Multiplicative ℤ where
  toFun := WalkHomotopyClass.lift (fun p ↦ Multiplicative.ofAdd (walkWinding c p))
    fun _ _ h ↦ congr_arg Multiplicative.ofAdd (h.walkWinding_eq c)
  map_one' := by
    rw [DiscreteFundamentalGroup.one_def, WalkHomotopyClass.id_def, WalkHomotopyClass.lift_mk,
      walkWinding_nil, ofAdd_zero]
  map_mul' a b := by
    induction a using DiscreteFundamentalGroup.ind with
    | hmk p =>
      induction b using DiscreteFundamentalGroup.ind with
      | hmk q =>
        rw [← DiscreteFundamentalGroup.mk_append]
        simp only [DiscreteFundamentalGroup.mk_def, WalkHomotopyClass.lift_mk]
        rw [walkWinding_append, ofAdd_add]

@[simp]
theorem windingHom_mk (c : X.Coloring (ZMod 3)) {v₀ : V} (p : X.Walk v₀ v₀) :
    windingHom c v₀ (DiscreteFundamentalGroup.mk p) = Multiplicative.ofAdd (walkWinding c p) := by
  simp only [windingHom, MonoidHom.coe_mk, OneHom.coe_mk,
    DiscreteFundamentalGroup.mk_def, WalkHomotopyClass.lift_mk]

/-- Canonical proper `ZMod 3`-coloring of `K₃ = addCayley ({1, -1} : Set (ZMod 3))` by the identity
map. -/
def cayleyZModThreeIdColoring :
    (addCayley ({1, -1} : Set (ZMod 3))).Coloring (ZMod 3) :=
  Coloring.mk id fun {_ _} hadj ↦ (addCayley_adj _ _ _).mp hadj |>.1

@[simp]
theorem cayleyZModThreeIdColoring_apply (x : ZMod 3) :
    cayleyZModThreeIdColoring x = x := by
  rfl

/-- Group isomorphism `π₁(Cay(ℤ/3ℤ, {±1}), v₀) ≃* Multiplicative ℤ` realized by the discrete winding
number with respect to the identity coloring. -/
def discreteFundamentalGroupCayleyZModThreeMulEquiv (v₀ : ZMod 3) :
    DiscreteFundamentalGroup (addCayley ({1, -1} : Set (ZMod 3))) v₀ ≃* Multiplicative ℤ := by
  let S3 : Set (ZMod 3) := {1, -1}
  have hsymm : S3 = -S3 := by
    ext x
    simp only [S3, mem_neg, mem_insert_iff, mem_singleton_iff, neg_eq_iff_eq_neg, neg_neg]
    tauto
  have h0 : (0 : ZMod 3) ∉ S3 := by decide
  refine MulEquiv.ofBijective (windingHom cayleyZModThreeIdColoring v₀) ⟨?_, ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    induction g using DiscreteFundamentalGroup.ind with
    | hmk p =>
      rw [MonoidHom.mem_ker, windingHom_mk] at hg
      have hw0 : walkWinding cayleyZModThreeIdColoring p = 0 := Multiplicative.ofAdd.injective hg
      have hsum0 : walkStepSum cayleyZModThreeIdColoring p = 0 := by
        have := three_mul_walkWinding cayleyZModThreeIdColoring p
        omega
      let sPos : S3 := ⟨1, by simp [S3]⟩
      let sNeg : S3 := ⟨-1, by simp [S3]⟩
      have hs_cases : ∀ t : S3, t = sPos ∨ t = sNeg := by
        rintro ⟨t, ht⟩
        simp only [S3, mem_insert_iff, mem_singleton_iff] at ht
        rcases ht with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hws_sign : ∀ {a b : ZMod 3} (q : (addCayley S3).Walk a b),
          walkStepSum cayleyZModThreeIdColoring q =
            cayleyWalkSteps hsymm q sPos - cayleyWalkSteps hsymm q sNeg := by
        intro a b q
        induction q with
        | nil => simp
        | @cons a b d hadj q' ih =>
          rw [walkStepSum_cons, cayleyWalkSteps_cons, Finsupp.add_apply, Finsupp.add_apply, ih]
          rcases hs_cases (cayleyEdgeStep hsymm hadj) with heq | heq
          · rw [heq]
            have hdiff1 : b - a = 1 := by
              have hv := congr_arg Subtype.val heq
              simpa [sPos] using hv
            have hne_s : sPos ≠ sNeg := by decide
            simp only [edgeStepSign, cayleyZModThreeIdColoring_apply, hdiff1, ↓reduceIte,
              Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne_s)]
            omega
          · rw [heq]
            have hdiff_m1 : b - a = -1 := by
              have hv := congr_arg Subtype.val heq
              simpa [sNeg] using hv
            have hne1 : b - a ≠ 1 := by rw [hdiff_m1]; decide
            have hne_s : sNeg ≠ sPos := by decide
            simp only [edgeStepSign, cayleyZModThreeIdColoring_apply, hne1, ↓reduceIte,
              Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne_s)]
            omega
      rw [hws_sign p] at hsum0
      have hab_eq : cayleyWalkSteps hsymm p sPos = cayleyWalkSteps hsymm p sNeg := by omega
      have hf_eq : cayleyWalkSteps hsymm p =
          (cayleyWalkSteps hsymm p sPos) • (Finsupp.single sPos 1 + Finsupp.single sNeg 1) := by
        ext t
        rw [smul_add, Finsupp.add_apply, Finsupp.smul_single, Finsupp.smul_single]
        simp only [smul_eq_mul, mul_one]
        rcases hs_cases t with rfl | rfl
        · have hne_s : sNeg ≠ sPos := by decide
          simp [Finsupp.single_eq_of_ne (Ne.symm hne_s)]
        · have hne_s : sPos ≠ sNeg := by decide
          simp [Finsupp.single_eq_of_ne (Ne.symm hne_s), hab_eq]
      have hmem_amb : cayleyWalkSteps hsymm p ∈ homotopyRelationAmbSubgroup S3 hsymm := by
        have hsNeg : symmNeg hsymm sPos = sNeg := by ext; simp [sPos, sNeg]
        rw [hf_eq, ← hsNeg]
        exact (homotopyRelationAmbSubgroup S3 hsymm).zsmul_mem
          (spur_mem_homotopyRelationAmbSubgroup hsymm sPos) _
      apply (discreteFundamentalGroupAddCayleyAnyBaseMulEquiv hsymm h0 v₀).injective
      rw [map_one, discreteFundamentalGroupAddCayleyAnyBaseMulEquiv_apply,
        cayleyPi1ToRelQuotient_mk]
      have hq0 : QuotientAddGroup.mk
          (⟨cayleyWalkSteps hsymm p,
            by simp [mem_relationLattice_iff, evalSteps_cayleyWalkSteps]⟩ :
            relationLattice S3) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr
          ((mem_homotopyRelationSubgroup_iff hsymm).mpr hmem_amb)
      rw [hq0, ofAdd_zero]
  · intro z
    let n := Multiplicative.toAdd z
    have h01 : (addCayley S3).Adj v₀ (v₀ + 1) := by
      rw [addCayley_adj]
      refine ⟨fun h ↦ ?_, Or.inl (by simp [S3])⟩
      have h10 : (1 : ZMod 3) = 0 := add_left_cancel (h.symm.trans (add_zero v₀).symm)
      exact absurd h10 (by decide)
    have h12 : (addCayley S3).Adj (v₀ + 1) (v₀ + 2) := by
      rw [addCayley_adj]
      refine ⟨fun h ↦ ?_, Or.inl ?_⟩
      · have hdiff : (1 : ZMod 3) = 2 := add_left_cancel h
        exact absurd hdiff (by decide)
      · have hsub : -(v₀ + 1) + (v₀ + 2) = 1 := by ring
        rw [hsub]; simp [S3]
    have h20 : (addCayley S3).Adj (v₀ + 2) v₀ := by
      rw [addCayley_adj]
      refine ⟨fun h ↦ ?_, Or.inl ?_⟩
      · have h2 : (2 : ZMod 3) = 0 := add_left_cancel (h.trans (add_zero v₀).symm)
        exact absurd h2 (by decide)
      · have hsub : -(v₀ + 2) + v₀ = 1 := by
          have : (-2 : ZMod 3) = 1 := by decide
          calc -(v₀ + 2) + v₀ = (-2 : ZMod 3) := by ring
            _ = 1 := this
        rw [hsub]; simp [S3]
    let tri : (addCayley S3).Walk v₀ v₀ := .cons h01 (.cons h12 (.cons h20 .nil))
    have htri_wind : walkWinding cayleyZModThreeIdColoring tri = 1 := by
      have hs1 : (v₀ + 1) - v₀ = 1 := by ring
      have hs2 : (v₀ + 2) - (v₀ + 1) = 1 := by ring
      have hs3 : v₀ - (v₀ + 2) = 1 := by
        have : (-2 : ZMod 3) = 1 := by decide
        calc v₀ - (v₀ + 2) = (-2 : ZMod 3) := by ring
          _ = 1 := this
      simp [walkWinding, walkStepSum, edgeStepSign, tri, hs1, hs2, hs3]
    refine ⟨(DiscreteFundamentalGroup.mk tri) ^ n, ?_⟩
    rw [map_zpow, windingHom_mk, htri_wind]
    have hz_eq : z = Multiplicative.ofAdd n :=
      Multiplicative.toAdd.injective (by rw [toAdd_ofAdd])
    rw [hz_eq, ← ofAdd_zsmul, zsmul_one, Int.cast_id]

@[simp]
theorem discreteFundamentalGroupCayleyZModThreeMulEquiv_apply (v₀ : ZMod 3)
    (g : DiscreteFundamentalGroup (addCayley ({1, -1} : Set (ZMod 3))) v₀) :
    discreteFundamentalGroupCayleyZModThreeMulEquiv v₀ g =
      windingHom cayleyZModThreeIdColoring v₀ g := by
  rfl

/-- Functorial pushforward compatibility: pushing forward along `coloringToCayleyZModThreeHom c` and
identifying `π₁(Cay(ℤ/3ℤ, {±1}), coloringToCayleyZModThreeHom c v₀) ≃* Multiplicative ℤ` coincides
with `windingHom c v₀`. -/
theorem discreteFundamentalGroupMap_coloring_eq_windingHom
    (c : X.Coloring (ZMod 3)) (v₀ : V) :
    (discreteFundamentalGroupCayleyZModThreeMulEquiv
      (coloringToCayleyZModThreeHom c v₀)).toMonoidHom.comp
      (discreteFundamentalGroupMap (coloringToCayleyZModThreeHom c) v₀) =
      windingHom c v₀ := by
  ext g
  induction g using DiscreteFundamentalGroup.ind with
  | hmk p =>
    rw [MonoidHom.comp_apply, discreteFundamentalGroupMap_mk, MulEquiv.coe_toMonoidHom,
      discreteFundamentalGroupCayleyZModThreeMulEquiv_apply, windingHom_mk, windingHom_mk]
    congr 1
    have hsum : ∀ {u v : V} (q : X.Walk u v),
        walkStepSum cayleyZModThreeIdColoring (q.map (coloringToCayleyZModThreeHom c)) =
          walkStepSum c q := by
      intro u v q
      induction q with
      | nil => rfl
      | cons hadj q' ih =>
        simp only [Walk.map_cons, walkStepSum_cons, ih]
        rfl
    rw [walkWinding, walkWinding, hsum p]

/-- Parity of `walkWinding`: every closed walk `p` of odd length has odd discrete winding number
`Odd (walkWinding c p)` (and in particular `walkWinding c p ≠ 0`). -/
theorem odd_walkWinding_of_odd_length (c : X.Coloring (ZMod 3)) {v₀ : V}
    (p : X.Walk v₀ v₀) (hodd : Odd p.length) :
    Odd (walkWinding c p) := by
  have hmod2 : ∀ {u v : V} (q : X.Walk u v), walkStepSum c q % 2 = (q.length : ℤ) % 2 := by
    intro u v q
    induction q with
    | nil => rfl
    | cons hadj q' ih =>
      rw [walkStepSum_cons, Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have hs : edgeStepSign c hadj = 1 ∨ edgeStepSign c hadj = -1 := by
        dsimp only [edgeStepSign]
        split_ifs <;> simp
      rcases hs with h1 | hm1 <;> omega
  have h3 := three_mul_walkWinding c p
  obtain ⟨k, hk⟩ := hodd
  have hpar := hmod2 p
  rw [hk] at hpar
  rw [Int.odd_iff]
  omega

end WindingNumber

end Papers.arxiv_2410_11028
