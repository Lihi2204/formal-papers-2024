module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Marín-Aragón, R. Tapia-Ramos,
   "C-semigroups with its induced order", arXiv:2409.02299 (v1),
   https://arxiv.org/abs/2409.02299.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
public import Papers.arxiv_2409_02299.FrobeniusInvariants

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Extended Conductor, Extended Sporadic Elements, and General Extended Wilf's Conjecture

This module formalizes the extended conductor $c(S)$, the extended sporadic count $n(S)$, and the
open `GeneralExtendedWilfConjecture` predicate from Section 5 of *C-semigroups with its induced
order* (`arXiv:2409.02299v1`) under standard Lean axioms, proving finiteness, the partition
identity $c(S) = |\mathcal{H}(S)| + n(S)$, specialization at $p = 1$ to classical
`AddSubmonoid.WilfConjecture`, verification on `exampleOneSemigroup`, and concrete sharpness
witnesses for the cone-order relation $\leq_{\mathcal{C}}$ and full-dimensionality
$\dim \mathcal{C} = p$.

## Main declarations

- `Papers.arxiv_2409_02299.extendedConductorSet`,
  `Papers.arxiv_2409_02299.extendedSporadicSet`,
  `Papers.arxiv_2409_02299.extendedConductor`,
  `Papers.arxiv_2409_02299.extendedSporadicCount`,
  `Papers.arxiv_2409_02299.IsCSemigroup.extendedConductor_eq_gapCard_add_sporadic`: extended
  conductor and sporadic sets under the cone order $\leq_{\mathcal{C}}$, finiteness for every
  $\mathcal{C}$-semigroup, and $c(S) = |\mathcal{H}(S)| + n(S)$.
- `Papers.arxiv_2409_02299.IsExtendedWilf`,
  `Papers.arxiv_2409_02299.GeneralExtendedWilfConjecture`,
  `Papers.arxiv_2409_02299.GeneralExtendedWilfConjecture.wilfConjecture`,
  `Papers.arxiv_2409_02299.isExtendedWilf_exampleOneSemigroup`: the open-conjecture predicate
  $p \cdot c(S) \leq e(S) \cdot n(S)$ on full-dimensional cones $\dim \mathcal{C} = p$, its
  implication of classical `AddSubmonoid.WilfConjecture`, and concrete verification on
  `exampleOneSemigroup` ($2 \cdot 3 \leq 6 \cdot 1$).
- `Papers.arxiv_2409_02299.sporadicSet_semigroupLE_eq_empty`,
  `Papers.arxiv_2409_02299.exists_not_isExtendedWilf_dim_lt`: verification that using $\leq_S$ in
  place of $\leq_{\mathcal{C}}$ collapses the sporadic set to $\emptyset$, and a $1$-dimensional
  cone in $\mathbb{N}^2$ witnessing failure of $p \cdot c(S) \leq e(S) \cdot n(S)$ when
  $\dim \mathcal{C} < p$.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2409.02299v1`), Section 5
(`s:wilf`, lines 275--289):
- Extended invariants $c(S)$ and $n(S)$ (lines 279--282): `extendedConductorSet`,
  `extendedSporadicSet`, `extendedConductor`, `extendedSporadicCount`,
  `IsCSemigroup.finite_extendedConductorSet`, `IsCSemigroup.finite_extendedSporadicSet`,
  `IsCSemigroup.extendedConductor_eq_gapCard_add_sporadic`.
- General Extended Wilf's conjecture $e(S) n(S) \geq p c(S)$ (lines 284--287): `IsExtendedWilf`,
  `GeneralExtendedWilfConjecture`, `GeneralExtendedWilfConjecture.isExtendedWilf`,
  `GeneralExtendedWilfConjecture.wilfConjecture`, `isExtendedWilf_exampleOneSemigroup`.

## Formalization Notes

In `template.tex` (`arXiv:2409.02299v1`), Section 5 (`s:wilf`,
lines 280--285):
1. Lines 280--281 write bare $\leq$ in $c(S) = |\{a \in \mathcal{C} : a \leq b \text{ for some }
   b \in H(S)\}|$ and $n(S) = |\{a \in S : a \leq b \text{ for some } b \in H(S)\}|$. Under the
   standing convention $\leq = \leq_S$ from line 61, any $a \in S$ with $b - a \in S$ forces
   $b \in S$, so the sporadic set is identically empty (`sporadicSet_semigroupLE_eq_empty`) and
   $e(S) n(S) = 0 < p c(S)$ for every proper $\mathcal{C}$-semigroup with $p \geq 1$. Following
   the cited convention of Bilen--Sakran (`\cite{otrowilf}`), the intended partial order is the
   cone order $\leq_{\mathcal{C}}$ (`SemigroupLE C`).
2. Line 285 states $e(S) n(S) \geq p c(S)$ using the ambient coordinate dimension $p$ without
   requiring $\dim \mathcal{C} = p$. Embedding $\langle 2, 3 \rangle$ along the $1$-dimensional
   cone $\mathbb{N}(1, 0) \subseteq \mathbb{N}^2$ gives $e(S) = 2$, $n(S) = 1$, $c(S) = 2$, and
   $e(S) n(S) = 2 < 4 = 2 c(S)$ (`exists_not_isExtendedWilf_dim_lt`), so full dimensionality
   `AffineAddMonoid.dim C = p` is made explicit in `IsExtendedWilf` and
   `GeneralExtendedWilfConjecture`.
-/

@[expose] public section

namespace Papers.arxiv_2409_02299

private lemma latticePoints_ray_fin2 {v : Fin 2 → ℕ} (hv : v 0 = 1 ∨ v 1 = 1) :
    (ℚ ∙₊ natToRat 2 v).latticePoints (natToRat 2) = AddSubmonoid.closure {v} := by
  ext x; rw [PointedCone.mem_latticePoints, PointedCone.mem_hull_singleton,
    AddSubmonoid.mem_closure_singleton]
  constructor
  · rintro ⟨r, -, hr⟩; rcases hv with h0 | h1
    · refine ⟨x 0, ?_⟩; ext i; have hi := congrFun hr i
      simp only [natToRat_apply, Pi.smul_apply, smul_eq_mul,
        (by simpa [h0] using congrFun hr 0 : r = (x 0 : ℚ))] at hi
      rw [Pi.smul_apply, smul_eq_mul]; exact_mod_cast hi
    · refine ⟨x 1, ?_⟩; ext i; have hi := congrFun hr i
      simp only [natToRat_apply, Pi.smul_apply, smul_eq_mul,
        (by simpa [h1] using congrFun hr 1 : r = (x 1 : ℚ))] at hi
      rw [Pi.smul_apply, smul_eq_mul]; exact_mod_cast hi
  · rintro ⟨n, rfl⟩; exact ⟨(n : ℚ), Nat.cast_nonneg n, by ext i; simp⟩

/-! ### General Extended Wilf's Conjecture -/

section ExtendedWilf

/-- The extended conductor set `{a ∈ C | ∃ b ∈ gapSet C S, SemigroupLE C a b}` of `S` in `C`. -/
def extendedConductorSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {a ∈ (C : Set (Fin p → ℕ)) | ∃ b ∈ gapSet C S, SemigroupLE C a b}

lemma extendedConductorSet_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    extendedConductorSet C S = {a ∈ (C : Set (Fin p → ℕ)) | ∃ b ∈ gapSet C S, SemigroupLE C a b} :=
  rfl

@[simp, grind =]
lemma mem_extendedConductorSet_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {a : Fin p → ℕ} :
    a ∈ extendedConductorSet C S ↔ a ∈ C ∧ ∃ b ∈ gapSet C S, SemigroupLE C a b := Iff.rfl

/-- The extended sporadic set `{a ∈ S | ∃ b ∈ gapSet C S, SemigroupLE C a b}` of `S` in `C`. -/
def extendedSporadicSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {a ∈ (S : Set (Fin p → ℕ)) | ∃ b ∈ gapSet C S, SemigroupLE C a b}

lemma extendedSporadicSet_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    extendedSporadicSet C S = {a ∈ (S : Set (Fin p → ℕ)) | ∃ b ∈ gapSet C S, SemigroupLE C a b} :=
  rfl

@[simp, grind =]
lemma mem_extendedSporadicSet_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {a : Fin p → ℕ} :
    a ∈ extendedSporadicSet C S ↔ a ∈ S ∧ ∃ b ∈ gapSet C S, SemigroupLE C a b := Iff.rfl

/-- For every `C`-semigroup `S`, `extendedConductorSet C S` is finite. -/
theorem IsCSemigroup.finite_extendedConductorSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) : (extendedConductorSet C S).Finite := by
  classical
  refine (finite_coordWeight_le p (hS.finite_gapSet.toFinset.sup coordWeight)).subset fun a ha ↦ ?_
  obtain ⟨-, b, hb, c, -, rfl⟩ := mem_extendedConductorSet_iff.mp ha
  exact (show coordWeight a ≤ coordWeight (a + c) by
    simp only [coordWeight_apply, Pi.add_apply]
    exact Finset.sum_le_sum fun i _ ↦ Nat.le_add_right _ _).trans
    (Finset.le_sup (f := coordWeight) (hS.finite_gapSet.mem_toFinset.mpr hb))

/-- For every `C`-semigroup `S`, `extendedSporadicSet C S` is finite. -/
theorem IsCSemigroup.finite_extendedSporadicSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) : (extendedSporadicSet C S).Finite :=
  hS.finite_extendedConductorSet.subset fun _ ha ↦
    ⟨hS.le (mem_extendedSporadicSet_iff.mp ha).1, (mem_extendedSporadicSet_iff.mp ha).2⟩

/-- The extended conductor `c(S) = |extendedConductorSet C S|`. -/
noncomputable def extendedConductor {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : ℕ :=
  (extendedConductorSet C S).ncard

lemma extendedConductor_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    extendedConductor C S = (extendedConductorSet C S).ncard := rfl

/-- The extended sporadic count `n(S) = |extendedSporadicSet C S|`. -/
noncomputable def extendedSporadicCount {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : ℕ :=
  (extendedSporadicSet C S).ncard

lemma extendedSporadicCount_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    extendedSporadicCount C S = (extendedSporadicSet C S).ncard := rfl

/-- The extended conductor partitions into gaps and extended sporadic elements:
`c(S) = |gapSet C S| + n(S)`. -/
theorem IsCSemigroup.extendedConductor_eq_gapCard_add_sporadic {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) :
    extendedConductor C S = (gapSet C S).ncard + extendedSporadicCount C S := by
  classical
  have hunion : extendedConductorSet C S = gapSet C S ∪ extendedSporadicSet C S := by
    ext a; simp only [mem_extendedConductorSet_iff, Set.mem_union, mem_gapSet_iff,
      mem_extendedSporadicSet_iff]
    refine ⟨fun ⟨haC, b, hb, hle⟩ ↦ if haS : a ∈ S then Or.inr ⟨haS, b, hb, hle⟩ else
      Or.inl ⟨haC, haS⟩, fun h ↦ h.elim (fun ⟨haC, haS⟩ ↦ ⟨haC, a, ⟨haC, haS⟩,
      SemigroupLE.refl C a⟩) fun ⟨haS, b, hb, hle⟩ ↦ ⟨hS.le haS, b, hb, hle⟩⟩
  have hdisj : Disjoint (gapSet C S) (extendedSporadicSet C S) :=
    Set.disjoint_left.mpr fun _ ha hb ↦
      (mem_gapSet_iff.mp ha).2 (mem_extendedSporadicSet_iff.mp hb).1
  rw [extendedConductor_def, extendedSporadicCount_def, hunion,
    Set.ncard_union_eq hdisj hS.finite_gapSet hS.finite_extendedSporadicSet]

/-- Predicate asserting `p * c(S) ≤ e(S) * n(S)` for a `C`-semigroup `S` on a full-dimensional
cone `C` (`dim C = p`). -/
def IsExtendedWilf {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Prop :=
  IsCSemigroup C S ∧ AffineAddMonoid.dim C = p ∧
    p * extendedConductor C S ≤ cEmbeddingDimension S * extendedSporadicCount C S

lemma isExtendedWilf_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    IsExtendedWilf C S ↔ IsCSemigroup C S ∧ AffineAddMonoid.dim C = p ∧
      p * extendedConductor C S ≤ cEmbeddingDimension S * extendedSporadicCount C S := Iff.rfl

theorem isExtendedWilf_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} :
    IsExtendedWilf C S ↔ IsCSemigroup C S ∧ AffineAddMonoid.dim C = p ∧
      p * extendedConductor C S ≤ cEmbeddingDimension S * extendedSporadicCount C S := Iff.rfl

/-- **General Extended Wilf's Conjecture** (open problem): for every `p : ℕ` and every
`C`-semigroup `S` in a full-dimensional integer polyhedral cone `C ⊆ ℕᵖ` (`dim C = p`),
`p * extendedConductor C S ≤ cEmbeddingDimension S * extendedSporadicCount C S`. -/
def GeneralExtendedWilfConjecture : Prop :=
  ∀ (p : ℕ) (C S : AddSubmonoid (Fin p → ℕ)),
    IsCSemigroup C S → AffineAddMonoid.dim C = p →
      p * extendedConductor C S ≤ cEmbeddingDimension S * extendedSporadicCount C S

lemma generalExtendedWilfConjecture_def : GeneralExtendedWilfConjecture ↔
    ∀ (p : ℕ) (C S : AddSubmonoid (Fin p → ℕ)), IsCSemigroup C S → AffineAddMonoid.dim C = p →
      p * extendedConductor C S ≤ cEmbeddingDimension S * extendedSporadicCount C S := Iff.rfl

/-- Assuming `GeneralExtendedWilfConjecture`, every `C`-semigroup on a full-dimensional cone
satisfies `IsExtendedWilf C S`. -/
theorem GeneralExtendedWilfConjecture.isExtendedWilf (hW : GeneralExtendedWilfConjecture)
    {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S)
    (hdim : AffineAddMonoid.dim C = p) : IsExtendedWilf C S := ⟨hS, hdim, hW p C S hS hdim⟩

/-- `GeneralExtendedWilfConjecture` specializes at `p = 1`, `C = ⊤` to classical
`AddSubmonoid.WilfConjecture` for numerical semigroups. -/
theorem GeneralExtendedWilfConjecture.wilfConjecture (hW : GeneralExtendedWilfConjecture) :
    AddSubmonoid.WilfConjecture := by
  intro S₀ hS₀; by_cases htop : S₀ = ⊤
  · subst htop; exact AddSubmonoid.isWilfNumerical_top
  · let e₁ : (Fin 1 → ℕ) ≃+ ℕ :=
      { toFun := fun x ↦ x 0, invFun := fun n _ ↦ n, right_inv := fun _ ↦ rfl
        left_inv := fun x ↦ by ext i; fin_cases i; rfl, map_add' := fun _ _ ↦ rfl }
    have he_inj : Function.Injective e₁.symm := e₁.symm.injective
    let S : AddSubmonoid (Fin 1 → ℕ) := S₀.comap e₁.toAddMonoidHom
    have hgap : gapSet (⊤ : AddSubmonoid (Fin 1 → ℕ)) S = e₁.symm '' S₀.numericalGaps := by
      ext x; simp only [mem_gapSet_iff, AddSubmonoid.mem_top, true_and, Set.mem_image,
        AddSubmonoid.mem_numericalGaps, AddSubmonoid.mem_comap, AddEquiv.coe_toAddMonoidHom, S]
      exact ⟨fun hx ↦ ⟨e₁ x, hx, e₁.symm_apply_apply x⟩,
        fun ⟨n, hn, hnx⟩ ↦ hnx ▸ by simpa [e₁] using hn⟩
    have hS_C : IsCSemigroup (⊤ : AddSubmonoid (Fin 1 → ℕ)) S :=
      isCSemigroup_of_finite_gapSet (isIntegerPolyhedralCone_top 1) (fun _ _ ↦ trivial)
        (hgap ▸ hS₀.finite_numericalGaps.image e₁.symm)
    let F : ℕ := S₀.numericalFrobenius.toNat
    have hF_int := Int.toNat_of_nonneg (AddSubmonoid.numericalFrobenius_nonneg hS₀ htop)
    have hF_not := AddSubmonoid.numericalFrobenius_toNat_notMem hS₀ htop
    have hadd1 := AddSubmonoid.numericalFrobenius_add_one S₀
    have hcond_eq : S₀.numericalConductor = F + 1 := by omega
    have hcond_set : extendedConductorSet (⊤ : AddSubmonoid (Fin 1 → ℕ)) S =
        e₁.symm '' Set.Iio S₀.numericalConductor := by
      ext x; simp only [mem_extendedConductorSet_iff, AddSubmonoid.mem_top, true_and,
        Set.mem_image, Set.mem_Iio]
      constructor
      · rintro ⟨b, hb, c, -, hxc⟩
        have hbS' : b 0 ∉ S₀ := fun h ↦ (mem_gapSet_iff.mp hb).2 (by simpa [S, e₁] using h)
        have hb_le : b 0 ≤ F := by
          by_contra! hgt; exact hbS' (AddSubmonoid.mem_of_numericalFrobenius_lt hS₀ (by omega))
        have h0 : x 0 + c 0 = b 0 := congrFun hxc 0; exact ⟨x 0, by omega, e₁.symm_apply_apply x⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨e₁.symm F, mem_gapSet_iff.mpr ⟨trivial, by simpa [S, e₁] using hF_not⟩,
          semigroupLE_iff.mpr ⟨e₁.symm (F - n), trivial, by ext i; fin_cases i; simp [e₁]; omega⟩⟩
    have hspor_set : extendedSporadicSet (⊤ : AddSubmonoid (Fin 1 → ℕ)) S =
        e₁.symm '' S₀.sporadicSet := by
      ext x
      simp only [mem_extendedSporadicSet_iff, Set.mem_image, AddSubmonoid.mem_sporadicSet_iff]
      refine ⟨fun ⟨hxS, hb⟩ ↦ ?_, fun ⟨n, ⟨hnS, hnC⟩, hnx⟩ ↦ hnx ▸ ⟨by simpa [S, e₁] using hnS,
        (mem_extendedConductorSet_iff.mp (hcond_set ▸ (⟨n, hnC, rfl⟩ :
          e₁.symm n ∈ e₁.symm '' Set.Iio S₀.numericalConductor))).2⟩⟩
      have hxC : x ∈ extendedConductorSet (⊤ : AddSubmonoid (Fin 1 → ℕ)) S := ⟨trivial, hb⟩
      rw [hcond_set, Set.mem_image] at hxC; obtain ⟨n, hn, hnx⟩ := hxC
      exact ⟨e₁ x, ⟨by simpa [S, e₁] using hxS, by rw [← hnx]; simpa [e₁] using hn⟩,
        e₁.symm_apply_apply x⟩
    have hmin_set : minimalGenerators S = e₁.symm '' S₀.minimalGenerators := by
      ext x; rw [minimalGenerators_eq_multiplicitySet, mem_multiplicitySet_iff]
      simp only [Set.mem_image, AddSubmonoid.mem_minimalGenerators_iff,
        AddSubmonoid.isMinimalGenerator_iff]
      refine ⟨fun ⟨hxS, hx0, hmin⟩ ↦ ?_, fun ⟨n, ⟨hnS, hn0, hnd⟩, hnx⟩ ↦ hnx ▸
        ⟨by simpa [S, e₁] using hnS, fun h0 ↦ hn0.ne' (by simpa [e₁] using congrFun h0 0),
          fun y hyS hy0 hle ↦ ?_⟩⟩
      · refine ⟨e₁ x, ⟨by simpa [S, e₁] using hxS,
          Nat.pos_of_ne_zero fun h0 ↦ hx0 (by ext i; fin_cases i; exact h0),
          fun a ha b hb ha0 hb0 hab ↦ ?_⟩, e₁.symm_apply_apply x⟩
        have heq := hmin (e₁.symm a) (by simpa [S, e₁] using ha)
          (fun h ↦ ha0.ne' (by simpa [e₁] using congrFun h 0)) (semigroupLE_iff.mpr
            ⟨e₁.symm b, by simpa [S, e₁] using hb, by ext i; fin_cases i; exact hab.symm⟩)
        have ha_eq : a = e₁ x := by simpa [e₁] using congrFun heq 0
        omega
      · obtain ⟨c, hcS, hyc⟩ := semigroupLE_iff.mp hle
        have hc0 : c = 0 := by
          by_contra hc_ne
          exact hnd (e₁ y) (by simpa [S, e₁] using hyS) (e₁ c) (by simpa [S, e₁] using hcS)
            (Nat.pos_of_ne_zero fun h ↦ hy0 (by ext i; fin_cases i; exact h))
            (Nat.pos_of_ne_zero fun h ↦ hc_ne (by ext i; fin_cases i; exact h))
            (by simpa [e₁] using (congrFun hyc 0).symm)
        rw [← hyc, hc0, add_zero]
    have hwilf := hW 1 ⊤ S hS_C (dim_top_pi_nat 1)
    rw [extendedConductor_def, hcond_set, Set.ncard_image_of_injective _ he_inj, ← Finset.coe_range,
      Set.ncard_coe_finset, Finset.card_range, extendedSporadicCount_def, hspor_set,
      Set.ncard_image_of_injective _ he_inj, ← AddSubmonoid.sporadicCount_def,
      cEmbeddingDimension_def, hmin_set, Set.ncard_image_of_injective _ he_inj,
      ← AddSubmonoid.embeddingDimension_def, one_mul] at hwilf
    rw [AddSubmonoid.isWilfNumerical_iff_conductor]; exact ⟨hS₀, hwilf⟩

/-- The concrete two-dimensional `C`-semigroup `exampleOneSemigroup` in `diagCone` satisfies
`IsExtendedWilf` (`2 * 3 ≤ 6 * 1`). -/
theorem isExtendedWilf_exampleOneSemigroup : IsExtendedWilf diagCone exampleOneSemigroup := by
  have hspor_set : extendedSporadicSet diagCone exampleOneSemigroup = {![0, 0]} := by
    ext a; rw [mem_extendedSporadicSet_iff, gapSet_exampleOneSemigroup, Set.mem_singleton_iff]
    refine ⟨fun ⟨haS, b, hbg, c, hc, hac⟩ ↦ ?_, fun h ↦ h ▸ ⟨by simp [mem_exampleOneSemigroup_iff],
      ![1, 1], Or.inl rfl, semigroupLE_iff.mpr ⟨![1, 1], by simp, by ext i; fin_cases i <;> simp⟩⟩⟩
    obtain ⟨ha1, ha0⟩ := mem_exampleOneSemigroup_iff.mp haS
    rw [mem_diagCone_iff] at ha1 hc; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbg
    have h0 : a 0 + c 0 = b 0 := congrFun hac 0; have h1 : a 1 + c 1 = b 1 := congrFun hac 1
    have hbeq : b 0 = b 1 := by rcases hbg with rfl | rfl <;> rfl
    have hle2 : a 0 ≤ 2 := by rcases hbg with rfl | rfl <;> simp at h0 <;> omega
    rcases (by omega : a 0 = 0 ∨ a 0 = 1 ∨ a 0 = 2) with h | h | h
    · ext i; fin_cases i <;> simp [h, (by omega : a 1 = 0)]
    · exact absurd (by ext i; fin_cases i <;> simp [h, (by omega : a 1 = 1)]) ha0.1
    · exact absurd (by ext i; fin_cases i <;> simp [h, (by omega : a 1 = 2)]) ha0.2
  have hn : extendedSporadicCount diagCone exampleOneSemigroup = 1 := by
    rw [extendedSporadicCount_def, hspor_set, Set.ncard_singleton]
  have hc : extendedConductor diagCone exampleOneSemigroup = 3 := by
    rw [isCSemigroup_exampleOneSemigroup.extendedConductor_eq_gapCard_add_sporadic,
      gapSet_exampleOneSemigroup, hn, show ({![1, 1], ![2, 2]} : Set (Fin 2 → ℕ)) =
        ↑({![1, 1], ![2, 2]} : Finset (Fin 2 → ℕ)) by simp, Set.ncard_coe_finset]; decide
  refine ⟨isCSemigroup_exampleOneSemigroup, dim_diagCone, ?_⟩
  rw [hc, hn, cEmbeddingDimension_exampleOneSemigroup]

/-- Replacing `SemigroupLE C` by the semigroup order `SemigroupLE S` makes the sporadic set
`{a ∈ S | ∃ b ∈ gapSet C S, SemigroupLE S a b}` identically empty. -/
theorem sporadicSet_semigroupLE_eq_empty {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    {a ∈ (S : Set (Fin p → ℕ)) | ∃ b ∈ gapSet C S, SemigroupLE S a b} = ∅ := by
  ext a; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false, not_and,
    not_exists]
  intro haS b hb hle; obtain ⟨c, hcS, rfl⟩ := semigroupLE_iff.mp hle
  exact (mem_gapSet_iff.mp hb).2 (S.add_mem haS hcS)

/-- On the `1`-dimensional cone `ℕ · (1, 0) ⊆ ℕ²`, the `C`-semigroup generated by `(2, 0)` and
`(3, 0)` has `e(S) * n(S) = 2 * 1 < 2 * 2 = 2 * c(S)`, showing full dimensionality `dim C = p` is
necessary in `GeneralExtendedWilfConjecture`. -/
theorem exists_not_isExtendedWilf_dim_lt :
    ∃ (C S : AddSubmonoid (Fin 2 → ℕ)), IsCSemigroup C S ∧ AffineAddMonoid.dim C < 2 ∧
      cEmbeddingDimension S * extendedSporadicCount C S < 2 * extendedConductor C S := by
  let C : AddSubmonoid (Fin 2 → ℕ) := AddSubmonoid.closure {![1, 0]}
  let S : AddSubmonoid (Fin 2 → ℕ) := AddSubmonoid.closure {![2, 0], ![3, 0]}
  have hC : IsIntegerPolyhedralCone C := by
    simpa [latticePoints_ray_fin2 (Or.inl (rfl : (![1, 0] : Fin 2 → ℕ) 0 = 1))] using
      isIntegerPolyhedralCone_of_hull_nat ({![1, 0]} : Finset (Fin 2 → ℕ))
  have hC_mem : ∀ x : Fin 2 → ℕ, x ∈ C ↔ x 1 = 0 := fun x ↦ by
    rw [AddSubmonoid.mem_closure_singleton]
    exact ⟨fun ⟨n, hn⟩ ↦ by simpa using (congrFun hn 1).symm,
      fun h1 ↦ ⟨x 0, by ext i; fin_cases i <;> simp [h1]⟩⟩
  have hS_le : S ≤ C := AddSubmonoid.closure_le.mpr fun y hy ↦ by
    rcases hy with rfl | rfl <;> rw [SetLike.mem_coe, hC_mem] <;> rfl
  have h2S : (![2, 0] : Fin 2 → ℕ) ∈ S := AddSubmonoid.subset_closure (by simp)
  have h3S : (![3, 0] : Fin 2 → ℕ) ∈ S := AddSubmonoid.subset_closure (by simp)
  have hS_mem : ∀ x : Fin 2 → ℕ, x ∈ S ↔ x 1 = 0 ∧ x 0 ≠ 1 := fun x ↦ ⟨fun hx ↦
    ⟨(hC_mem x).mp (hS_le hx), AddSubmonoid.closure_induction (fun y hy ↦ by
      rcases hy with rfl | rfl <;> decide) (by decide)
      (fun a b _ _ ha hb h1 ↦ by simp at h1; omega) hx⟩, fun ⟨hx1, hx0⟩ ↦ by
    suffices h : ∀ n : ℕ, n ≠ 1 → ![n, 0] ∈ S by
      simpa [show ![x 0, 0] = x by ext i; fin_cases i <;> simp [hx1]] using h (x 0) hx0
    intro n hn; induction n using Nat.strong_induction_on with | ind k ih =>
      rcases (by omega : k = 0 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
      · simp [show (![0, 0] : Fin 2 → ℕ) = 0 by ext i; fin_cases i <;> rfl]
      · exact h2S
      · exact h3S
      · rw [show (![k, 0] : Fin 2 → ℕ) = ![k - 2, 0] + ![2, 0] by
          ext i; fin_cases i; { simp; omega }; { simp }]
        exact S.add_mem (ih (k - 2) (by omega) (by omega)) h2S⟩
  have hgap : gapSet C S = {![1, 0]} := by
    ext x; rw [mem_gapSet_iff, Set.mem_singleton_iff, hC_mem, hS_mem]
    refine ⟨fun ⟨hx1, hxS⟩ ↦ ?_, by rintro rfl; simp⟩
    have hx0 : x 0 = 1 := by by_contra h; exact hxS ⟨hx1, h⟩
    ext i; fin_cases i <;> simp [hx0, hx1]
  have hS_C : IsCSemigroup C S :=
    isCSemigroup_of_finite_gapSet hC (fun _ hx ↦ hS_le hx) (hgap ▸ Set.finite_singleton _)
  let _ : IsAffineAddMonoid C := hC.isAffineAddMonoid
  let e : (Fin 1 → ℕ) ≃+ C :=
    { toFun := fun y ↦ ⟨y 0 • ![1, 0], C.nsmul_mem (AddSubmonoid.subset_closure rfl) (y 0)⟩
      invFun := fun x _ ↦ x.1 0, left_inv := fun y ↦ by ext i; fin_cases i; simp
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        have h1 := (hC_mem x).mp hx; ext i; fin_cases i <;> simp [h1])
      map_add' := fun a b ↦ Subtype.ext (by ext i; fin_cases i <;> simp) }
  have hdim : AffineAddMonoid.dim C = 1 :=
    (AffineAddMonoid.dim_congr e.symm).trans (AffineAddMonoid.dim_pi_nat 1)
  have hspor_set : extendedSporadicSet C S = {![0, 0]} := by
    ext a; rw [mem_extendedSporadicSet_iff, hgap, Set.mem_singleton_iff, hS_mem]
    refine ⟨fun ⟨⟨ha1, ha0⟩, b, hbg, c, hc, hac⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨rfl, by decide⟩, ![1, 0],
      rfl, semigroupLE_iff.mpr ⟨![1, 0], AddSubmonoid.subset_closure rfl,
        by ext i; fin_cases i <;> simp⟩⟩⟩
    rw [Set.mem_singleton_iff] at hbg; subst hbg
    have h0 : a 0 + c 0 = 1 := by simpa using congrFun hac 0
    ext i; fin_cases i <;> simp [(by omega : a 0 = 0), ha1]
  have hmin_sub : minimalGenerators S ⊆ {![2, 0], ![3, 0]} := by
    intro x hx; rw [minimalGenerators_eq_multiplicitySet, mem_multiplicitySet_iff] at hx
    obtain ⟨hxS, hx0, hmin⟩ := hx; obtain ⟨hx1, hne1⟩ := (hS_mem x).mp hxS
    have hx_ge2 : 2 ≤ x 0 := by
      by_contra! hlt; apply hx0; ext i; fin_cases i; { simp; omega }; { exact hx1 }
    by_contra hx_not; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx_not
    have hx_ge4 : 4 ≤ x 0 := by
      by_contra! hlt; interval_cases hx0v : x 0
      · exact hx_not.1 (by ext i; fin_cases i <;> simp [hx1, hx0v])
      · exact hx_not.2 (by ext i; fin_cases i <;> simp [hx1, hx0v])
    exact hx_not.1 (hmin ![2, 0] h2S (by decide) (semigroupLE_iff.mpr ⟨![x 0 - 2, 0],
      (hS_mem _).mpr ⟨rfl, by simp; omega⟩,
      by ext i; fin_cases i; { simp; omega }; { simp [hx1] }⟩)).symm
  have he_le : cEmbeddingDimension S ≤ 2 := by
    rw [cEmbeddingDimension_def]; refine (Set.ncard_le_ncard hmin_sub (Set.toFinite _)).trans ?_
    rw [show ({![2, 0], ![3, 0]} : Set (Fin 2 → ℕ)) =
      ↑({![2, 0], ![3, 0]} : Finset (Fin 2 → ℕ)) by simp, Set.ncard_coe_finset]
    exact Finset.card_le_two
  have hn : extendedSporadicCount C S = 1 := by
    rw [extendedSporadicCount_def, hspor_set, Set.ncard_singleton]
  have hc : extendedConductor C S = 2 := by
    rw [hS_C.extendedConductor_eq_gapCard_add_sporadic, hgap, Set.ncard_singleton, hn]
  refine ⟨C, S, hS_C, by omega, ?_⟩; rw [hc, hn, mul_one]; omega

end ExtendedWilf

end Papers.arxiv_2409_02299
