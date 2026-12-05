module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Bosi, Asier Estevan, Magali Zuanon,
   "Partial representations of orderings", arXiv:2401.13383, https://arxiv.org/abs/2401.13383,
   DOI: https://doi.org/10.1142/S0218488518500228. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Extension.SchmeidlerCompleteness
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2401_13383.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Piecewise

/-!
# Lexicographic Jump Examples and Schmeidler Connected Totality

This module formalizes the lexicographic jump examples (`ℚ ×ₗ Bool`, `ℝ ×ₗ Bool`), Schmeidler's
completeness lemma, the clopen-domain and nontriviality repairs for connected totality, and the
isolated-point remark in Bosi, Estevan, and Zuanon, *Partial representations of orderings*
(`arXiv:2401.13383`), under standard Lean axioms.

## Source correspondence

- `main.tex` L655–699: `exists_isPartialMultiUtilityRep_of_isMultiUtilityRep`,
  `exists_isPartialRichterPelegRep_of_isRichterPelegMultiUtilityRep`,
  `exists_isRichterPelegUtility_lex_rat_bool`, `lexRatBoolU`, `lexRatBoolV`, `lexRatBoolFamily`,
  `lexRatBoolFamily_eq_of_equiv_nat`, `isContinuousPartialRichterPelegRep_lex_rat_bool`,
  `lexRealBoolU`, `lexRealBoolV`, `lexRealBoolFamily`,
  `exists_partialRichterPeleg_not_richterPelegMultiUtility_lex_real_bool`.
- `main.tex` L927–962, L1578–1590 (`\label{lSchm}`, Appendix Lemma): `schmeidler_lemma`,
  `not_forall_isClosed_contour_of_finite_continuous_partialMultiUtility`,
  `not_stdTotal_of_connected_symmetric_preorder_real`,
  `isRegularPreorder_of_clopen_continuous_partialMultiUtility`,
  `isOpen_strictContour_of_clopen_continuous_partialRichterPeleg`,
  `stdTotal_of_connected_clopen_partialRichterPeleg`, `isEmbedding_inl_remarkExampleTop`,
  `isOpen_remarkExampleTop_iff`, `nhds_remarkExampleTop_inr_eq_inl_half`,
  `mem_nhds_remarkExampleTop_inr_iff`, `connectedSpace_remarkExample`,
  `mem_isolatedPoints_remarkExample_inr`, `isContinuousPartialRichterPelegRep_remarkExample`,
  `not_exists_continuous_isMultiUtilityRep_remarkExample`,
  `not_exists_upperSemicontinuous_isMultiUtilityRep_remarkExample`,
  `not_exists_lowerSemicontinuous_isMultiUtilityRep_remarkExample`.

## Formalization Notes

- Example `\label{notrep}` (`main.tex` L664–699): `ℚ ×ₗ Bool` is countable and admits a
  Richter–Peleg utility (`exists_isRichterPelegUtility_lex_rat_bool`); replacing `ℚ` by `ℝ` yields
  the genuine separation (`exists_partialRichterPeleg_not_richterPelegMultiUtility_lex_real_bool`).
- Proposition `\label{propositiontotal}` (`main.tex` L932–947) and Appendix Lemma (`main.tex`
  L1578–1590): clopen domains and nonempty `StrictPart` are necessary
  (`not_forall_isClosed_contour_of_finite_continuous_partialMultiUtility`,
  `not_stdTotal_of_connected_symmetric_preorder_real`), and adding them repairs both results
  (`isRegularPreorder_of_clopen_continuous_partialMultiUtility`,
  `stdTotal_of_connected_clopen_partialRichterPeleg`).
-/

public section

namespace Papers.arxiv_2401_13383

open Filter Order Prod Set Topology

section LexicographicJumpExamples

/-- Every total multi-utility representable relation admits a partial multi-utility
representation. -/
theorem exists_isPartialMultiUtilityRep_of_isMultiUtilityRep {X : Type*} {R : X → X → Prop}
    (h : ∃ U₀ : Set (X → ℝ), IsMultiUtility R U₀) :
    ∃ U : Set (X →. ℝ), IsPartialMultiUtilityRep R U := by
  rcases h with ⟨U₀, hU₀⟩
  by_cases hne : U₀.Nonempty
  · exact ⟨PFun.lift '' U₀, (isPartialMultiUtilityRep_lift_iff hne).mpr hU₀⟩
  · rw [not_nonempty_iff_eq_empty] at hne; subst hne
    have hall : ∀ x y : X, R x y := fun x y ↦
      ((isMultiUtility_iff.mp hU₀).2 x y).mpr fun _ h ↦ False.elim h
    exact ⟨PFun.lift '' {fun _ ↦ (0 : ℝ)}, (isPartialMultiUtilityRep_lift_iff
      (singleton_nonempty _)).mpr (IsMultiUtility.of_forall_iff fun x y ↦ by simp [hall x y])⟩

/-- Every total Richter–Peleg multi-utility representable relation admits a partial Richter–Peleg
multi-utility representation. -/
theorem exists_isPartialRichterPelegRep_of_isRichterPelegMultiUtilityRep {X : Type*}
    {R : X → X → Prop} (h : ∃ U₀ : Set (X → ℝ), IsRichterPelegMultiUtility R U₀) :
    ∃ U : Set (X →. ℝ), IsPartialRichterPelegRep R U := by
  rcases h with ⟨U₀, hU₀⟩
  by_cases hne : U₀.Nonempty
  · exact ⟨PFun.lift '' U₀, (isPartialRichterPelegRep_lift_iff hne).mpr hU₀⟩
  · rw [not_nonempty_iff_eq_empty] at hne; subst hne
    have hall : ∀ x y : X, R x y := fun x y ↦
      ((isMultiUtility_iff.mp hU₀.isMultiUtility).2 x y).mpr fun _ h ↦ False.elim h
    exact ⟨PFun.lift '' {fun _ ↦ (0 : ℝ)}, (isPartialRichterPelegRep_lift_iff
      (singleton_nonempty _)).mpr (isRichterPelegMultiUtility_iff.mpr
      ⟨IsMultiUtility.of_forall_iff fun x y ↦ by simp [hall x y], fun u hu ↦ by
        rw [mem_singleton_iff.mp hu, isRichterPelegUtility_iff]
        exact ⟨isIsotonic_iff.mpr fun _ _ _ ↦ le_rfl,
          fun _ _ hxy ↦ (hxy.2 (hall _ _)).elim⟩⟩)⟩

/-- Countability of `ℚ ×ₗ Bool` yields a strictly monotone real utility, hence a singleton total
Richter–Peleg multi-utility representation of `(· ≤ ·)` on `ℚ ×ₗ Bool`. -/
theorem exists_isRichterPelegUtility_lex_rat_bool :
    ∃ u : ℚ ×ₗ Bool → ℝ,
      IsRichterPelegUtility (· ≤ ·) u ∧ IsRichterPelegMultiUtility (· ≤ ·) {u} := by
  classical
  obtain ⟨g₀, hg₀⟩ := exists_surjective_nat (ℚ × Bool)
  let g : ℕ → ℚ ×ₗ Bool := fun n ↦ toLex (g₀ n)
  have hg : Function.Surjective g := toLex.surjective.comp hg₀
  let f : (ℚ ×ₗ Bool) → ℕ → ℝ := fun x n ↦ if g n < x then ((1 : ℝ) / 2) ^ n else 0
  have hf₀ : ∀ x n, 0 ≤ f x n := fun x n ↦ by dsimp [f]; split_ifs <;> positivity
  have hfs : ∀ x, Summable (f x) := fun x ↦ summable_geometric_two.of_nonneg_of_le (hf₀ x)
    fun n ↦ by dsimp [f]; split_ifs <;> linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  let u : ℚ ×ₗ Bool → ℝ := fun x ↦ ∑' n : ℕ, f x n
  have hu : StrictMono u := fun x y hxy ↦ by
    obtain ⟨k, rfl⟩ := hg x
    refine Summable.tsum_lt_tsum_of_nonneg (i := k) (hf₀ (g k)) (fun n ↦ ?_) ?_ (hfs y)
    · dsimp [f]; split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (h1.trans hxy)).elim
      · positivity
      · exact le_rfl
    · dsimp [f]; rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hxy).elim]; positivity
  have hrp : IsRichterPelegUtility (· ≤ ·) u := isRichterPelegUtility_le_iff_strictMono.mpr hu
  exact ⟨u, hrp, isRichterPelegMultiUtility_iff.mpr
    ⟨IsMultiUtility.of_forall_iff fun x y ↦ by simp [hu.le_iff_le],
      fun v hv ↦ mem_singleton_iff.mp hv ▸ hrp⟩⟩

private noncomputable def lexJumpU {L : Type*} [LinearOrder L] (ι : L → ℝ) (q : L) :
    L ×ₗ Bool →. ℝ :=
  mkPFun {x | (ofLex x).2 = false ∨ x = toLex (q, true)} fun x ↦
    if x.1 ≤ toLex (q, false) then ι (ofLex x.1).1 - 1 else ι (ofLex x.1).1

private noncomputable def lexJumpV {L : Type*} [LinearOrder L] (ι : L → ℝ) (q : L) :
    L ×ₗ Bool →. ℝ :=
  mkPFun {x | (ofLex x).2 = true ∨ x = toLex (q, false)} fun x ↦
    if x.1 ≤ toLex (q, false) then ι (ofLex x.1).1 else ι (ofLex x.1).1 + 1

private lemma lex_le_false_iff {L : Type*} [LinearOrder L] {q : L} {x : L ×ₗ Bool} :
    x ≤ toLex (q, false) ↔ x < toLex (q, true) := by
  obtain ⟨⟨p, b⟩, rfl⟩ := toLex.surjective x; cases b <;> simp [Prod.Lex.lt_iff, le_iff_lt_or_eq]

private lemma continuous_lex_fst {L : Type*} [LinearOrder L] [TopologicalSpace (L ×ₗ Bool)]
    [OrderTopology (L ×ₗ Bool)] {ι : L → ℝ} (hmono : StrictMono ι)
    (hgt : ∀ (r : ℝ) (p : L), r < ι p → ∃ q : L, r < ι q ∧ q < p)
    (hlt : ∀ (r : ℝ) (p : L), ι p < r → ∃ q : L, p < q ∧ ι q < r) :
    Continuous (fun x : L ×ₗ Bool ↦ ι (ofLex x).1) := by
  rw [OrderTopology.continuous_iff]; intro r
  have heq₁ : (fun x : L ×ₗ Bool ↦ ι (ofLex x).1) ⁻¹' Ioi r =
      ⋃ (q : L) (_ : r < ι q), Ioi (toLex (q, true)) := by
    ext x; obtain ⟨⟨p, b⟩, rfl⟩ := toLex.surjective x
    simp only [mem_preimage, mem_Ioi, mem_iUnion, exists_prop]
    exact ⟨fun hrp ↦ let ⟨q, hrq, hqp⟩ := hgt r p hrp; ⟨q, hrq, Prod.Lex.lt_iff.mpr (Or.inl hqp)⟩,
      fun ⟨q, hrq, hqx⟩ ↦ hrq.trans (hmono ((Prod.Lex.lt_iff.mp hqx).elim id
        fun ⟨_, htb⟩ ↦ by cases b <;> cases htb))⟩
  have heq₂ : (fun x : L ×ₗ Bool ↦ ι (ofLex x).1) ⁻¹' Iio r =
      ⋃ (q : L) (_ : ι q < r), Iio (toLex (q, false)) := by
    ext x; obtain ⟨⟨p, b⟩, rfl⟩ := toLex.surjective x
    simp only [mem_preimage, mem_Iio, mem_iUnion, exists_prop]
    exact ⟨fun hpr ↦ let ⟨q, hpq, hqr⟩ := hlt r p hpr; ⟨q, hqr, Prod.Lex.lt_iff.mpr (Or.inl hpq)⟩,
      fun ⟨q, hqr, hxq⟩ ↦ (hmono ((Prod.Lex.lt_iff.mp hxq).elim id
        fun ⟨_, hbf⟩ ↦ by cases b <;> cases hbf)).trans hqr⟩
  rw [heq₁, heq₂]
  exact ⟨isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioi,
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Iio⟩

private lemma isContinuousPFun_lexJump {L : Type*} [LinearOrder L] [TopologicalSpace (L ×ₗ Bool)]
    [OrderTopology (L ×ₗ Bool)] {ι : L → ℝ}
    (hcont : Continuous (fun x : L ×ₗ Bool ↦ ι (ofLex x).1)) (q : L) :
    IsContinuousPFun (lexJumpU ι q) ∧ IsContinuousPFun (lexJumpV ι q) := by
  have hcl : IsClopen {x : L ×ₗ Bool | x ≤ toLex (q, false)} := ⟨isClosed_Iic,
    (Set.ext fun _ ↦ lex_le_false_iff :
      {x : L ×ₗ Bool | x ≤ toLex (q, false)} = Iio (toLex (q, true))) ▸ isOpen_Iio⟩
  have hfr : ∀ a ∈ frontier {x : L ×ₗ Bool | x ≤ toLex (q, false)}, False := fun a ha ↦ by
    rw [frontier, hcl.1.closure_eq, hcl.2.interior_eq, Set.sdiff_self] at ha; exact ha
  exact ⟨isContinuousPFun_mkPFun_iff.mpr ((continuous_if (fun a ha ↦ (hfr a ha).elim)
      (hcont.sub continuous_const).continuousOn hcont.continuousOn).comp continuous_subtype_val),
    isContinuousPFun_mkPFun_iff.mpr ((continuous_if (fun a ha ↦ (hfr a ha).elim)
      hcont.continuousOn (hcont.add continuous_const).continuousOn).comp continuous_subtype_val)⟩

private lemma isPartialRichterPelegRep_lexJump {L : Type*} [LinearOrder L] {ι : L → ℝ}
    (hmono : StrictMono ι) :
    IsPartialRichterPelegRep (· ≤ ·) (range (lexJumpU ι) ∪ range (lexJumpV ι)) := by
  let U := range (lexJumpU ι) ∪ range (lexJumpV ι)
  let g : L → L ×ₗ Bool → ℝ := fun q x ↦
    if x ≤ toLex (q, false) then ι (ofLex x).1 - 1 else ι (ofLex x).1
  have hg_lt : ∀ (q : L) ⦃x y : L ×ₗ Bool⦄, x < y →
      ((ofLex x).1 = (ofLex y).1 → (ofLex x).1 = q) → g q x < g q y := by
    intro q x y hxy heq
    obtain ⟨⟨p₁, b₁⟩, rfl⟩ := toLex.surjective x; obtain ⟨⟨p₂, b₂⟩, rfl⟩ := toLex.surjective y
    rcases Prod.Lex.lt_iff.mp hxy with hp | ⟨hp, hb⟩
    · dsimp [g] at hp ⊢; have hι := hmono hp
      split_ifs with h1 h2 h3
      · linarith
      · linarith
      · exact (h1 (hxy.le.trans h3)).elim
      · exact hι
    · dsimp [g] at hp hb heq ⊢; have hq := heq hp; subst hp hq; cases b₁ <;> cases b₂
      · cases hb
      · have hnot : ¬ (toLex (p₁, true) ≤ toLex (p₁, false)) := by simp [Prod.Lex.le_iff]
        rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim,
          ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]; linarith
      · cases hb
      · cases hb
  have hstrict : ∀ w ∈ U, ∀ ⦃x y : L ×ₗ Bool⦄, x < y →
      ∀ (hx : x ∈ w.Dom) (hy : y ∈ w.Dom), w.asSubtype ⟨x, hx⟩ < w.asSubtype ⟨y, hy⟩ := by
    rintro w (⟨q, rfl⟩ | ⟨q, rfl⟩) x y hxy hx hy
    · refine hg_lt q hxy fun hp ↦ ?_
      obtain ⟨⟨p₁, b₁⟩, rfl⟩ := toLex.surjective x; obtain ⟨⟨p₂, b₂⟩, rfl⟩ := toLex.surjective y
      dsimp at hp; subst hp; rcases Prod.Lex.lt_iff.mp hxy with h | ⟨_, hb⟩
      · exact (lt_irrefl _ h).elim
      · cases b₁ <;> cases b₂ <;> dsimp at hb
        · cases hb
        · exact congr_arg Prod.fst (toLex.injective (hy.resolve_left Bool.noConfusion))
        · cases hb
        · cases hb
    · have hv (z : L ×ₗ Bool) : (if z ≤ toLex (q, false) then ι (ofLex z).1 else
          ι (ofLex z).1 + 1) = g q z + 1 := by dsimp [g]; split_ifs <;> ring
      change (if x ≤ toLex (q, false) then ι (ofLex x).1 else ι (ofLex x).1 + 1) <
        (if y ≤ toLex (q, false) then ι (ofLex y).1 else ι (ofLex y).1 + 1)
      rw [hv x, hv y]; refine (add_lt_add_iff_right 1).mpr (hg_lt q hxy fun hp ↦ ?_)
      obtain ⟨⟨p₁, b₁⟩, rfl⟩ := toLex.surjective x; obtain ⟨⟨p₂, b₂⟩, rfl⟩ := toLex.surjective y
      dsimp at hp; subst hp; rcases Prod.Lex.lt_iff.mp hxy with h | ⟨_, hb⟩
      · exact (lt_irrefl _ h).elim
      · cases b₁ <;> cases b₂ <;> dsimp at hb
        · cases hb
        · exact congr_arg Prod.fst (toLex.injective (hx.resolve_left Bool.noConfusion))
        · cases hb
        · cases hb
  have hpair : ∀ x y : L ×ₗ Bool, ∃ w ∈ U, x ∈ w.Dom ∧ y ∈ w.Dom := fun x y ↦ by
    obtain ⟨⟨p₁, b₁⟩, rfl⟩ := toLex.surjective x; obtain ⟨⟨p₂, b₂⟩, rfl⟩ := toLex.surjective y
    cases b₁ <;> cases b₂
    · exact ⟨lexJumpU ι p₁, Or.inl ⟨p₁, rfl⟩, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨lexJumpU ι p₂, Or.inl ⟨p₂, rfl⟩, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨lexJumpU ι p₁, Or.inl ⟨p₁, rfl⟩, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨lexJumpV ι p₁, Or.inr ⟨p₁, rfl⟩, Or.inl rfl, Or.inl rfl⟩
  rw [isPartialRichterPelegRep_iff, isPartialMultiUtilityRep_iff]
  refine ⟨⟨⟨fun _ ↦ le_rfl⟩, fun x y hne ↦ ⟨fun hle ↦ ?_, fun ⟨⟨u, huU, hleu⟩, _⟩ ↦ ?_⟩⟩,
    fun x y hsp ↦ ?_⟩
  · have hlt := lt_of_le_of_ne hle hne; obtain ⟨u, huU, hxu, hyu⟩ := hpair x y
    exact ⟨⟨u, huU, pFunLeAt_iff.mpr ⟨hxu, hyu, (hstrict u huU hlt hxu hyu).le⟩⟩,
      fun v hv hxv hyv ↦ (hstrict v hv hlt hxv hyv).le⟩
  · rcases pFunLeAt_iff.mp hleu with ⟨hxu, hyu, hleu⟩
    by_contra hnle; exact (hstrict u huU (not_le.mp hnle) hyu hxu).not_ge hleu
  · have hlt := lt_of_le_not_ge hsp.1 hsp.2; obtain ⟨u, huU, hxu, hyu⟩ := hpair x y
    exact ⟨⟨u, huU, pFunLtAt_iff.mpr ⟨hxu, hyu, hstrict u huU hlt hxu hyu⟩⟩,
      fun v hv hxv hyv ↦ hstrict v hv hlt hxv hyv⟩

/-- First partial Richter–Peleg utility family member $u_q$ on `ℚ ×ₗ Bool` at jump point $q$. -/
noncomputable def lexRatBoolU (q : ℚ) : ℚ ×ₗ Bool →. ℝ := lexJumpU (fun p : ℚ ↦ (p : ℝ)) q
/-- Second partial Richter–Peleg utility family member $v_q$ on `ℚ ×ₗ Bool` at jump point $q$. -/
noncomputable def lexRatBoolV (q : ℚ) : ℚ ×ₗ Bool →. ℝ := lexJumpV (fun p : ℚ ↦ (p : ℝ)) q
/-- Countable family $\{u_q, v_q \mid q \in \mathbb{Q}\}$ of partial functions on `ℚ ×ₗ Bool`. -/
noncomputable def lexRatBoolFamily : Set (ℚ ×ₗ Bool →. ℝ) := range lexRatBoolU ∪ range lexRatBoolV

lemma lexRatBoolFamily_def : lexRatBoolFamily = range lexRatBoolU ∪ range lexRatBoolV := by rfl

/-- Reindexing `lexRatBoolU` and `lexRatBoolV` along any `φ : ℚ ≃ ℕ` yields `lexRatBoolFamily`. -/
lemma lexRatBoolFamily_eq_of_equiv_nat (φ : ℚ ≃ ℕ) :
    {w | ∃ n : ℕ, w = lexRatBoolU (φ.symm n) ∨ w = lexRatBoolV (φ.symm n)} = lexRatBoolFamily := by
  ext w; simp only [mem_ofPred, lexRatBoolFamily_def, mem_union, mem_range]
  exact ⟨fun ⟨n, h⟩ ↦ h.imp (fun e ↦ ⟨φ.symm n, e.symm⟩) (fun e ↦ ⟨φ.symm n, e.symm⟩),
    fun h ↦ h.elim (fun ⟨q, hq⟩ ↦ ⟨φ q, Or.inl (by simp [hq])⟩)
      (fun ⟨q, hq⟩ ↦ ⟨φ q, Or.inr (by simp [hq])⟩)⟩

/-- Endowed with `Preorder.topology (ℚ ×ₗ Bool)`, `lexRatBoolFamily` is a countable continuous
partial Richter–Peleg multi-utility representation of `(· ≤ ·)`. -/
theorem isContinuousPartialRichterPelegRep_lex_rat_bool :
    lexRatBoolFamily.Countable ∧
      @IsContinuousPartialRichterPelegRep (ℚ ×ₗ Bool) (Preorder.topology (ℚ ×ₗ Bool))
        (· ≤ ·) lexRatBoolFamily := by
  let _ : TopologicalSpace (ℚ ×ₗ Bool) := Preorder.topology (ℚ ×ₗ Bool)
  have : OrderTopology (ℚ ×ₗ Bool) := ⟨rfl⟩
  have hcont : Continuous (fun x : ℚ ×ₗ Bool ↦ ((ofLex x).1 : ℝ)) :=
    continuous_lex_fst Rat.cast_strictMono
      (fun _ _ hrp ↦ let ⟨q, hrq, hqp⟩ := exists_rat_btwn hrp; ⟨q, hrq, Rat.cast_lt.mp hqp⟩)
      (fun _ _ hpr ↦ let ⟨q, hpq, hqr⟩ := exists_rat_btwn hpr; ⟨q, Rat.cast_lt.mp hpq, hqr⟩)
  exact ⟨(countable_range lexRatBoolU).union (countable_range lexRatBoolV),
    isContinuousPartialRichterPelegRep_iff.mpr
      ⟨isPartialRichterPelegRep_lexJump Rat.cast_strictMono,
        fun _ h ↦ h.elim (fun ⟨q, e⟩ ↦ e ▸ (isContinuousPFun_lexJump hcont q).1)
          fun ⟨q, e⟩ ↦ e ▸ (isContinuousPFun_lexJump hcont q).2⟩⟩

/-- First partial Richter–Peleg utility family member $u_q$ on `ℝ ×ₗ Bool` at jump point $q$. -/
noncomputable def lexRealBoolU (q : ℝ) : ℝ ×ₗ Bool →. ℝ := lexJumpU id q
/-- Second partial Richter–Peleg utility family member $v_q$ on `ℝ ×ₗ Bool` at jump point $q$. -/
noncomputable def lexRealBoolV (q : ℝ) : ℝ ×ₗ Bool →. ℝ := lexJumpV id q
/-- Family $\{u_q, v_q \mid q \in \mathbb{R}\}$ of partial functions on `ℝ ×ₗ Bool`. -/
noncomputable def lexRealBoolFamily : Set (ℝ ×ₗ Bool →. ℝ) :=
  range lexRealBoolU ∪ range lexRealBoolV

lemma lexRealBoolFamily_def :
    lexRealBoolFamily = range lexRealBoolU ∪ range lexRealBoolV := by rfl

/-- On `ℝ ×ₗ Bool` endowed with its order topology, `lexRealBoolFamily` is a continuous partial
Richter–Peleg multi-utility representation of `(· ≤ ·)`, whereas no total Richter–Peleg
multi-utility representation exists. -/
theorem exists_partialRichterPeleg_not_richterPelegMultiUtility_lex_real_bool :
    @IsContinuousPartialRichterPelegRep (ℝ ×ₗ Bool) (Preorder.topology (ℝ ×ₗ Bool))
        (· ≤ ·) lexRealBoolFamily ∧
      ¬ ∃ U : Set (ℝ ×ₗ Bool → ℝ), IsRichterPelegMultiUtility (· ≤ ·) U := by
  let _ : TopologicalSpace (ℝ ×ₗ Bool) := Preorder.topology (ℝ ×ₗ Bool)
  have : OrderTopology (ℝ ×ₗ Bool) := ⟨rfl⟩
  have hcont : Continuous (fun x : ℝ ×ₗ Bool ↦ (ofLex x).1) :=
    continuous_lex_fst strictMono_id (fun _ _ ↦ exists_between) (fun _ _ ↦ exists_between)
  exact ⟨isContinuousPartialRichterPelegRep_iff.mpr
    ⟨isPartialRichterPelegRep_lexJump strictMono_id,
      fun _ h ↦ h.elim (fun ⟨q, e⟩ ↦ e ▸ (isContinuousPFun_lexJump hcont q).1)
        fun ⟨q, e⟩ ↦ e ▸ (isContinuousPFun_lexJump hcont q).2⟩,
    PaperLib.Order.not_exists_isRichterPelegMultiUtility_lex_real_bool⟩

end LexicographicJumpExamples

section SchmeidlerAndConnectedTotality

/-- Schmeidler's completeness lemma: a preorder with nonempty strict part on a connected space whose
weak contour sets are closed and strict contour sets are open is total. -/
theorem schmeidler_lemma {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {R : X → X → Prop} [IsPreorder X R] (hstrict : ∃ a b : X, StrictPart R a b)
    (hreg : IsRegularPreorder R)
    (hopen : ∀ x : X, IsOpen (lowerStrictSet R x) ∧ IsOpen (upperStrictSet R x)) :
    Std.Total R :=
  PaperLib.Order.schmeidler_stdTotal_of_connected hstrict
    (isContinuousPreferenceRel_iff.mp (isRegularPreorder_iff_isContinuousPreferenceRel.mp hreg))
    (fun x ↦ by simpa only [lowerStrictSet_def, upperStrictSet_def] using hopen x)

/-- Two-ray partial order on `ℝ` comparing `(-∞, 0]` and `(0, +∞)` separately. -/
def twoRayRel (x y : ℝ) : Prop := (x ≤ 0 ∧ y ≤ 0 ∧ x ≤ y) ∨ (0 < x ∧ 0 < y ∧ x ≤ y)
@[simp, grind =] lemma twoRayRel_iff {x y : ℝ} :
    twoRayRel x y ↔ (x ≤ 0 ∧ y ≤ 0 ∧ x ≤ y) ∨ (0 < x ∧ 0 < y ∧ x ≤ y) := Iff.rfl
/-- Partial identity on `(-∞, 0]`. -/
noncomputable def twoRayU1 : ℝ →. ℝ := mkPFun (Iic 0) Subtype.val
/-- Partial identity on `(0, +∞)`. -/
noncomputable def twoRayU2 : ℝ →. ℝ := mkPFun (Ioi 0) Subtype.val

/-- Counterexample on connected `ℝ` refuting closed contour sets and totality for finite continuous
partial Richter–Peleg representations when domains are not clopen. -/
theorem not_forall_isClosed_contour_of_finite_continuous_partialMultiUtility :
    IsPreorder ℝ twoRayRel ∧ isolatedPoints twoRayRel = ∅ ∧
      (∃ a b : ℝ, StrictPart twoRayRel a b) ∧ ({twoRayU1, twoRayU2} : Set (ℝ →. ℝ)).Finite ∧
      IsContinuousPartialRichterPelegRep twoRayRel {twoRayU1, twoRayU2} ∧
      IsContinuousPartialMultiUtilityRep twoRayRel {twoRayU1, twoRayU2} ∧
      ¬ IsClosed (downContourSet twoRayRel 1) ∧ ¬ IsRegularPreorder twoRayRel ∧
      ¬ Std.Total twoRayRel := by
  have hrefl : Std.Refl twoRayRel := ⟨fun x ↦
    (le_or_gt x 0).imp (fun h ↦ ⟨h, h, le_rfl⟩) (fun h ↦ ⟨h, h, le_rfl⟩)⟩
  have htrans : IsTrans ℝ twoRayRel := ⟨fun _ _ _ hxy hyz ↦ by
    rcases hxy with ⟨hx, _, h1⟩ | ⟨hx, _, h1⟩ <;> rcases hyz with ⟨_, hz, h2⟩ | ⟨_, hz, h2⟩
    · exact Or.inl ⟨hx, hz, h1.trans h2⟩
    · linarith
    · linarith
    · exact Or.inr ⟨hx, hz, h1.trans h2⟩⟩
  have hpre : IsPreorder ℝ twoRayRel := {}
  have hiso : isolatedPoints twoRayRel = ∅ := by
    ext x; simp only [mem_isolatedPoints_iff, isRelIsolated_iff, mem_empty_iff_false, iff_false,
      not_forall]
    exact (le_or_gt x 0).elim
      (fun hx ↦ ⟨x - 1, by linarith,
        fun h ↦ h.2 (Or.inl ⟨by linarith, hx, by linarith⟩)⟩)
      fun hx ↦ ⟨x + 1, by linarith,
        fun h ↦ h.1 (Or.inr ⟨hx, by linarith, by linarith⟩)⟩
  have hstrict : ∃ a b : ℝ, StrictPart twoRayRel a b :=
    ⟨1, 2, strictPart_iff.mpr ⟨Or.inr ⟨by norm_num, by norm_num, by norm_num⟩,
      by rintro (⟨h, _, _⟩ | ⟨_, _, h⟩) <;> linarith⟩⟩
  have hrep : IsPartialRichterPelegRep twoRayRel {twoRayU1, twoRayU2} := by
    rw [isPartialRichterPelegRep_iff, isPartialMultiUtilityRep_iff]
    refine ⟨⟨hrefl, fun x y _ ↦ ⟨fun hxy ↦ ?_, fun ⟨⟨u, hu, hle⟩, _⟩ ↦ ?_⟩⟩, fun x y hsp ↦ ?_⟩
    · rcases hxy with ⟨hx, hy, hle⟩ | ⟨hx, hy, hle⟩
      · exact ⟨⟨twoRayU1, Or.inl rfl, pFunLeAt_iff.mpr ⟨hx, hy, hle⟩⟩,
          by rintro v (rfl | rfl) hxv _; exacts [hle, (not_lt_of_ge hx hxv).elim]⟩
      · exact ⟨⟨twoRayU2, Or.inr rfl, pFunLeAt_iff.mpr ⟨hx, hy, hle⟩⟩,
          by rintro v (rfl | rfl) hxv _; exacts [(not_lt_of_ge hxv hx).elim, hle]⟩
    · rcases pFunLeAt_iff.mp hle with ⟨hxu, hyu, hle⟩
      rcases hu with rfl | rfl; exacts [Or.inl ⟨hxu, hyu, hle⟩, Or.inr ⟨hxu, hyu, hle⟩]
    · rcases strictPart_iff.mp hsp with ⟨hxy, hnyx⟩
      have hne : x ≠ y := fun e ↦ hnyx (e ▸ hrefl.refl x)
      rcases hxy with ⟨hx, hy, hle⟩ | ⟨hx, hy, hle⟩
      · exact ⟨⟨twoRayU1, Or.inl rfl, pFunLtAt_iff.mpr ⟨hx, hy, lt_of_le_of_ne hle hne⟩⟩, by
          rintro v (rfl | rfl) hxv _; exacts [lt_of_le_of_ne hle hne, (not_lt_of_ge hx hxv).elim]⟩
      · exact ⟨⟨twoRayU2, Or.inr rfl, pFunLtAt_iff.mpr ⟨hx, hy, lt_of_le_of_ne hle hne⟩⟩, by
          rintro v (rfl | rfl) hxv _; exacts [(not_lt_of_ge hxv hx).elim, lt_of_le_of_ne hle hne]⟩
  have hcont : ∀ u ∈ ({twoRayU1, twoRayU2} : Set (ℝ →. ℝ)), IsContinuousPFun u := by
    rintro u (rfl | rfl) <;> exact isContinuousPFun_mkPFun_iff.mpr continuous_subtype_val
  have hncl : ¬ IsClosed (downContourSet twoRayRel 1) := fun hcl ↦ by
    have hmem := hcl.mem_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n : ℕ ↦ mem_downContourSet_iff.mpr (Or.inr ⟨by positivity,
        zero_lt_one, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩))
    rcases twoRayRel_iff.mp (mem_downContourSet_iff.mp hmem) with ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> linarith
  have hntot : ¬ Std.Total twoRayRel := fun htot ↦ by
    rcases htot.total 0 1 with (⟨_, h, _⟩ | ⟨h, _, _⟩) | (⟨h, _, _⟩ | ⟨_, h, _⟩) <;> linarith
  exact ⟨hpre, hiso, hstrict, toFinite _,
    isContinuousPartialRichterPelegRep_iff.mpr ⟨hrep, hcont⟩,
    isContinuousPartialMultiUtilityRep_iff.mpr ⟨(isPartialRichterPelegRep_iff.mp hrep).1, hcont⟩,
    hncl, fun hreg ↦ hncl (isRegularPreorder_iff.mp hreg 1).2, hntot⟩

/-- Continuous W-shaped tent map `x ↦ |(|x| - 1)|` on `ℝ`. -/
noncomputable def wTent (x : ℝ) : ℝ := |(|x| - 1)|
lemma wTent_def (x : ℝ) : wTent x = |(|x| - 1)| := by rfl
/-- Symmetric preorder on `ℝ` induced by equality of `wTent`. -/
def wTentRel (x y : ℝ) : Prop := wTent x = wTent y
@[simp, grind =] lemma wTentRel_iff {x y : ℝ} : wTentRel x y ↔ wTent x = wTent y := Iff.rfl

/-- Second counterexample on connected `ℝ` showing that even with clopen (`Set.univ`) domains, a
finite continuous partial Richter–Peleg representation without isolated points fails totality when
`StrictPart` is empty. -/
theorem not_stdTotal_of_connected_symmetric_preorder_real :
    let U : Set (ℝ →. ℝ) := {PFun.lift wTent, PFun.lift (-wTent)}
    IsPreorder ℝ wTentRel ∧ isolatedPoints wTentRel = ∅ ∧ U.Finite ∧
      (∀ u ∈ U, IsClopen u.Dom) ∧ IsContinuousPartialRichterPelegRep wTentRel U ∧
      ¬ Std.Total wTentRel := by
  intro U
  have hpre : IsPreorder ℝ wTentRel := { refl := fun _ ↦ rfl, trans := fun _ _ _ ↦ Eq.trans }
  have hiso : isolatedPoints wTentRel = ∅ := by
    ext x; simp only [mem_isolatedPoints_iff, isRelIsolated_iff, mem_empty_iff_false, iff_false,
      not_forall]
    by_cases hx : x = 0
    · subst hx; exact ⟨2, by norm_num, fun h ↦ h.1
        (by rw [wTentRel_iff, wTent_def, wTent_def]; norm_num)⟩
    · exact ⟨-x, neg_ne_self.mpr hx, fun h ↦ h.1
        (by rw [wTentRel_iff, wTent_def, wTent_def, abs_neg])⟩
  have hU_eq : U = PFun.lift '' ({wTent, -wTent} : Set (ℝ → ℝ)) := by ext u; simp [U]
  have hrep : IsPartialRichterPelegRep wTentRel U := by
    rw [hU_eq, isPartialRichterPelegRep_lift_iff ⟨wTent, Or.inl rfl⟩,
      isRichterPelegMultiUtility_iff]
    refine ⟨IsMultiUtility.of_forall_iff fun x y ↦ ?_, ?_⟩
    · simp only [wTentRel_iff, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
        Pi.neg_apply, neg_le_neg_iff]; exact le_antisymm_iff
    · rintro u (rfl | rfl) <;> rw [isRichterPelegUtility_iff, isIsotonic_iff]
      · exact ⟨fun _ _ h ↦ (wTentRel_iff.mp h).le, fun _ _ hsp ↦ (hsp.2 hsp.1.symm).elim⟩
      · exact ⟨fun _ _ h ↦ by simp [wTentRel_iff.mp h],
          fun _ _ hsp ↦ (hsp.2 hsp.1.symm).elim⟩
  have hcw : Continuous wTent := by rw [show wTent = fun x : ℝ ↦ |(|x| - 1)| from rfl]; fun_prop
  have hcont : ∀ u ∈ U, IsContinuousPFun u := fun _ h ↦
    h.elim (fun e ↦ e ▸ isContinuousPFun_lift_iff.mpr hcw)
      fun e ↦ e ▸ isContinuousPFun_lift_iff.mpr hcw.neg
  have hntot : ¬ Std.Total wTentRel := fun htot ↦ by
    rcases htot.total 0 1 with h | h <;>
      (rw [wTentRel_iff, wTent_def, wTent_def] at h; norm_num at h)
  exact ⟨hpre, hiso, toFinite _, by rintro u (rfl | rfl) <;> exact isClopen_univ,
    isContinuousPartialRichterPelegRep_iff.mpr ⟨hrep, hcont⟩, hntot⟩

private def contourDecomp {X : Type*} (U : Set (X →. ℝ)) (cmp : ℝ → ℝ → Prop) (x : X) : Set X :=
  (⋃ u ∈ U, ⋃ (hx : x ∈ u.Dom),
    Subtype.val '' (u.asSubtype ⁻¹' {t : ℝ | cmp (u.asSubtype ⟨x, hx⟩) t})) ∩
  (⋂ u ∈ U, ⋂ (hx : x ∈ u.Dom), u.Domᶜ ∪
    Subtype.val '' (u.asSubtype ⁻¹' {t : ℝ | cmp (u.asSubtype ⟨x, hx⟩) t}))

private lemma mem_contourDecomp_iff {X : Type*} {U : Set (X →. ℝ)} {cmp : ℝ → ℝ → Prop} {x y : X} :
    y ∈ contourDecomp U cmp x ↔
      (∃ u ∈ U, ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom),
        cmp (u.asSubtype ⟨x, hx⟩) (u.asSubtype ⟨y, hy⟩)) ∧
      (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
        cmp (v.asSubtype ⟨x, hx⟩) (v.asSubtype ⟨y, hy⟩)) := by
  simp only [contourDecomp, mem_inter_iff, mem_iUnion, mem_image, mem_preimage, mem_ofPred,
    Subtype.exists, exists_prop, mem_iInter, mem_union, mem_compl_iff]
  refine ⟨fun ⟨⟨u, hu, hx, _, hy, hc, rfl⟩, hall⟩ ↦ ⟨⟨u, hu, hx, hy, hc⟩, fun v hv hxv hyv ↦ ?_⟩,
    fun ⟨⟨u, hu, hx, hy, hc⟩, hall⟩ ↦ ⟨⟨u, hu, hx, y, hy, hc, rfl⟩,
      fun v hv hxv ↦ (em (y ∈ v.Dom)).symm.imp id fun hyv ↦ ⟨y, hyv, hall v hv hxv hyv, rfl⟩⟩⟩
  rcases (hall v hv hxv).resolve_left (not_not.mpr hyv) with ⟨_, _, hc', rfl⟩; exact hc'

private lemma isClosed_contourDecomp {X : Type*} [TopologicalSpace X] {U : Set (X →. ℝ)}
    (hfin : U.Finite) (hclopen : ∀ u ∈ U, IsClopen u.Dom) (hcont : ∀ u ∈ U, IsContinuousPFun u)
    {cmp : ℝ → ℝ → Prop} (hcmp : ∀ r : ℝ, IsClosed {t : ℝ | cmp r t}) (x : X) :
    IsClosed (contourDecomp U cmp x) := by
  have hA : ∀ u ∈ U, ∀ hx : x ∈ u.Dom,
      IsClosed (Subtype.val '' (u.asSubtype ⁻¹' {t : ℝ | cmp (u.asSubtype ⟨x, hx⟩) t})) :=
    fun u hu hx ↦ by
      obtain ⟨C, hC, hCeq⟩ := isClosed_induced_iff.mp
        ((hcmp _).preimage (isContinuousPFun_iff.mp (hcont u hu)))
      have heq : Subtype.val '' (u.asSubtype ⁻¹' {t : ℝ | cmp (u.asSubtype ⟨x, hx⟩) t}) =
          u.Dom ∩ C := by
        rw [← hCeq]; ext z
        exact ⟨fun ⟨⟨_, hyD⟩, hyC, e⟩ ↦ e ▸ ⟨hyD, hyC⟩, fun ⟨hzD, hzC⟩ ↦ ⟨⟨z, hzD⟩, hzC, rfl⟩⟩
      exact heq ▸ (hclopen u hu).1.inter hC
  exact (hfin.isClosed_biUnion fun u hu ↦ isClosed_iUnion_of_finite fun hx ↦ hA u hu hx).inter
    (isClosed_biInter fun u hu ↦ isClosed_iInter fun hx ↦
      (hclopen u hu).2.isClosed_compl.union (hA u hu hx))

private lemma isOpen_contourDecomp {X : Type*} [TopologicalSpace X] {U : Set (X →. ℝ)}
    (hfin : U.Finite) (hclopen : ∀ u ∈ U, IsClopen u.Dom) (hcont : ∀ u ∈ U, IsContinuousPFun u)
    {cmp : ℝ → ℝ → Prop} (hcmp : ∀ r : ℝ, IsOpen {t : ℝ | cmp r t}) (x : X) :
    IsOpen (contourDecomp U cmp x) := by
  have hA : ∀ u ∈ U, ∀ hx : x ∈ u.Dom,
      IsOpen (Subtype.val '' (u.asSubtype ⁻¹' {t : ℝ | cmp (u.asSubtype ⟨x, hx⟩) t})) :=
    fun u hu hx ↦ by
      obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp
        ((hcmp _).preimage (isContinuousPFun_iff.mp (hcont u hu)))
      have heq : Subtype.val '' (u.asSubtype ⁻¹' {t : ℝ | cmp (u.asSubtype ⟨x, hx⟩) t}) =
          u.Dom ∩ O := by
        rw [← hOeq]; ext z
        exact ⟨fun ⟨⟨_, hyD⟩, hyO, e⟩ ↦ e ▸ ⟨hyD, hyO⟩, fun ⟨hzD, hzO⟩ ↦ ⟨⟨z, hzD⟩, hzO, rfl⟩⟩
      exact heq ▸ (hclopen u hu).2.inter hO
  exact (isOpen_biUnion fun u hu ↦ isOpen_iUnion fun hx ↦ hA u hu hx).inter
    (hfin.isOpen_biInter fun u hu ↦ isOpen_iInter_of_finite fun hx ↦
      (hclopen u hu).1.isOpen_compl.union (hA u hu hx))

/-- Repaired contour-closedness lemma: if a preorder `R` without isolated points admits a finite
continuous partial multi-utility representation `U` with clopen domains, then `R` is topologically
regular. -/
theorem isRegularPreorder_of_clopen_continuous_partialMultiUtility {X : Type*}
    [TopologicalSpace X] {R : X → X → Prop} [IsPreorder X R]
    (hiso : isolatedPoints R = ∅) {U : Set (X →. ℝ)} (hfin : U.Finite)
    (hrep : IsContinuousPartialMultiUtilityRep R U) (hclopen : ∀ u ∈ U, IsClopen u.Dom) :
    IsRegularPreorder R := by
  rcases isContinuousPartialMultiUtilityRep_iff.mp hrep with ⟨hMU, hcont⟩
  rw [isRegularPreorder_iff]
  by_cases hsub : Subsingleton X
  · intro x
    have hup : upContourSet R x = univ := eq_univ_of_forall fun y ↦
      mem_upContourSet_iff.mpr (by rw [hsub.elim y x]; exact Std.Refl.refl x)
    have hdn : downContourSet R x = univ := eq_univ_of_forall fun y ↦
      mem_downContourSet_iff.mpr (by rw [hsub.elim y x]; exact Std.Refl.refl x)
    exact ⟨hup ▸ isClosed_univ, hdn ▸ isClosed_univ⟩
  · have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    have hcov : ∀ z : X, ∃ u ∈ U, z ∈ u.Dom := fun z ↦ by
      by_contra hnone; push Not at hnone
      have hz := mem_isolatedPoints_iff.mpr (hMU.isRelIsolated_of_forall_notMem_dom hnone)
      rw [hiso] at hz; exact hz
    have hall := (isPartialMultiUtilityRep_iff_forall_of_cover hcov).mp hMU
    refine fun x ↦ ⟨?_, ?_⟩
    · convert isClosed_contourDecomp (cmp := (· ≤ ·)) hfin hclopen hcont (fun _ ↦ isClosed_Ici) x
      ext z; rw [mem_upContourSet_iff, hall x z, mem_contourDecomp_iff]; simp only [pFunLeAt_iff]
    · convert isClosed_contourDecomp (cmp := fun a b ↦ b ≤ a) hfin hclopen hcont
        (fun _ ↦ isClosed_Iic) x
      ext y; rw [mem_downContourSet_iff, hall y x, mem_contourDecomp_iff]; simp only [pFunLeAt_iff]
      exact ⟨fun ⟨⟨u, hu, hy, hx, h⟩, ha⟩ ↦
          ⟨⟨u, hu, hx, hy, h⟩, fun v hv hx' hy' ↦ ha v hv hy' hx'⟩,
        fun ⟨⟨u, hu, hx, hy, h⟩, ha⟩ ↦
          ⟨⟨u, hu, hy, hx, h⟩, fun v hv hy' hx' ↦ ha v hv hx' hy'⟩⟩

/-- Under a finite continuous partial Richter–Peleg representation with clopen domains, all strict
lower and upper contour sets are open. -/
theorem isOpen_strictContour_of_clopen_continuous_partialRichterPeleg {X : Type*}
    [TopologicalSpace X] {R : X → X → Prop} {U : Set (X →. ℝ)} (hfin : U.Finite)
    (hrep : IsContinuousPartialRichterPelegRep R U) (hclopen : ∀ u ∈ U, IsClopen u.Dom) (x : X) :
    IsOpen (lowerStrictSet R x) ∧ IsOpen (upperStrictSet R x) := by
  rcases isContinuousPartialRichterPelegRep_iff.mp hrep with ⟨hRP, hcont⟩
  refine ⟨?_, ?_⟩
  · convert isOpen_contourDecomp (cmp := fun a b ↦ b < a) hfin hclopen hcont (fun _ ↦ isOpen_Iio) x
    ext y; rw [mem_lowerStrictSet_iff, hRP.strictPart_iff, mem_contourDecomp_iff]
    simp only [pFunLtAt_iff]
    exact ⟨fun ⟨⟨u, hu, hy, hx, h⟩, ha⟩ ↦ ⟨⟨u, hu, hx, hy, h⟩, fun v hv hx' hy' ↦ ha v hv hy' hx'⟩,
      fun ⟨⟨u, hu, hx, hy, h⟩, ha⟩ ↦ ⟨⟨u, hu, hy, hx, h⟩, fun v hv hy' hx' ↦ ha v hv hx' hy'⟩⟩
  · convert isOpen_contourDecomp (cmp := (· < ·)) hfin hclopen hcont (fun _ ↦ isOpen_Ioi) x
    ext z; rw [mem_upperStrictSet_iff, hRP.strictPart_iff, mem_contourDecomp_iff]
    simp only [pFunLtAt_iff]

/-- Repaired connected-totality theorem: on a connected space `X`, any preorder `R` without isolated
points and with nonempty `StrictPart` admitting a finite continuous partial Richter–Peleg
multi-utility representation `U` with clopen domains is total. -/
theorem stdTotal_of_connected_clopen_partialRichterPeleg {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {R : X → X → Prop} [IsPreorder X R] (hiso : isolatedPoints R = ∅)
    (hstrict : ∃ a b : X, StrictPart R a b) {U : Set (X →. ℝ)} (hfin : U.Finite)
    (hrep : IsContinuousPartialRichterPelegRep R U) (hclopen : ∀ u ∈ U, IsClopen u.Dom) :
    Std.Total R := by
  rcases isContinuousPartialRichterPelegRep_iff.mp hrep with ⟨hRP, hcont⟩
  exact schmeidler_lemma hstrict
    (isRegularPreorder_of_clopen_continuous_partialMultiUtility hiso hfin
      (isContinuousPartialMultiUtilityRep_iff.mpr
        ⟨(isPartialRichterPelegRep_iff.mp hRP).1, hcont⟩) hclopen)
    (isOpen_strictContour_of_clopen_continuous_partialRichterPeleg hfin hrep hclopen)

/-- Midpoint `1 / 2` in `[0, 1]` sharing open neighborhoods with the adjoined isolated point. -/
noncomputable def remarkExampleHalf : Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
/-- Retraction of `Icc (0 : ℝ) 1 ⊕ Unit` onto `Icc (0 : ℝ) 1` sending `Sum.inr ()` to `1 / 2`. -/
noncomputable def remarkExampleProj : Icc (0 : ℝ) 1 ⊕ Unit → Icc (0 : ℝ) 1 :=
  Sum.elim id fun _ ↦ remarkExampleHalf
/-- Topology on `Icc (0 : ℝ) 1 ⊕ Unit` induced by `remarkExampleProj`. -/
@[instance_reducible] noncomputable def remarkExampleTop :
    TopologicalSpace (Icc (0 : ℝ) 1 ⊕ Unit) :=
  TopologicalSpace.induced remarkExampleProj inferInstance

/-- The canonical inclusion `Sum.inl : [0, 1] → [0, 1] ⊕ Unit` is a topological embedding into
`remarkExampleTop`, so `remarkExampleTop` induces the usual topology on `[0, 1]`. -/
theorem isEmbedding_inl_remarkExampleTop :
    @Topology.IsEmbedding _ _ _ remarkExampleTop
      (Sum.inl : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 ⊕ Unit) := by
  let _ : TopologicalSpace (Icc (0 : ℝ) 1 ⊕ Unit) := remarkExampleTop
  refine ⟨⟨?_⟩, Sum.inl_injective⟩
  change (inferInstance : TopologicalSpace (Icc (0 : ℝ) 1)) =
    TopologicalSpace.induced Sum.inl (TopologicalSpace.induced remarkExampleProj inferInstance)
  rw [induced_compose]
  exact induced_id.symm

/-- Open sets in `remarkExampleTop` are precisely sets whose `[0, 1]`-slice is open in `[0, 1]`
and which contain `Sum.inr ()` iff they contain `Sum.inl (1 / 2)`. -/
theorem isOpen_remarkExampleTop_iff {S : Set (Icc (0 : ℝ) 1 ⊕ Unit)} :
    @IsOpen _ remarkExampleTop S ↔
      IsOpen (Sum.inl ⁻¹' S) ∧ (Sum.inr () ∈ S ↔ remarkExampleHalf ∈ Sum.inl ⁻¹' S) := by
  refine ⟨fun hS ↦ ?_, fun ⟨hO, hhalf⟩ ↦ isOpen_induced_iff.mpr ⟨Sum.inl ⁻¹' S, hO, ?_⟩⟩
  · obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hS
    have heq : Sum.inl ⁻¹' (remarkExampleProj ⁻¹' O) = O := by ext x; rfl
    exact ⟨heq ▸ hO, by rfl⟩
  · ext (x | ⟨⟩)
    · rfl
    · exact hhalf.symm

/-- In `remarkExampleTop`, `Sum.inr ()` and `Sum.inl (1 / 2)` have the exact same neighborhood
filter. -/
theorem nhds_remarkExampleTop_inr_eq_inl_half :
    @nhds _ remarkExampleTop (Sum.inr ()) =
      @nhds _ remarkExampleTop (Sum.inl remarkExampleHalf) := by
  ext S
  simp only [@mem_nhds_iff _ remarkExampleTop]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr_right fun hU ↦ ?_
  exact (isOpen_remarkExampleTop_iff.mp hU).2

/-- Open neighborhoods of `Sum.inr ()` in `remarkExampleTop` are generated by sets
`((0.5 - ε, 0.5 + ε) ∩ [0, 1]) ∪ {Sum.inr ()}` for `ε > 0`. -/
theorem mem_nhds_remarkExampleTop_inr_iff {N : Set (Icc (0 : ℝ) 1 ⊕ Unit)} :
    N ∈ @nhds _ remarkExampleTop (Sum.inr ()) ↔
      ∃ ε > 0, (∀ x : Icc (0 : ℝ) 1, |(x : ℝ) - 1 / 2| < ε → Sum.inl x ∈ N) ∧
        Sum.inr () ∈ N := by
  rw [@mem_nhds_iff _ remarkExampleTop]
  refine ⟨fun ⟨S, hSN, hS, hmem⟩ ↦ ?_, fun ⟨ε, hε, hball, hmem⟩ ↦ ?_⟩
  · obtain ⟨hO, hhalf⟩ := isOpen_remarkExampleTop_iff.mp hS
    have hnh : Sum.inl ⁻¹' S ∈ nhds remarkExampleHalf := hO.mem_nhds (hhalf.mp hmem)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hnh
    refine ⟨ε, hε, fun x hx ↦ hSN (hsub ?_), hSN hmem⟩
    change dist (x : ℝ) (remarkExampleHalf : ℝ) < ε
    simpa [Real.dist_eq, remarkExampleHalf] using hx
  · let O : Set (Icc (0 : ℝ) 1) := {x | |(x : ℝ) - 1 / 2| < ε}
    have hO : IsOpen O :=
      isOpen_lt (continuous_subtype_val.sub continuous_const).abs continuous_const
    refine ⟨remarkExampleProj ⁻¹' O, ?_, isOpen_induced_iff.mpr ⟨O, hO, rfl⟩, ?_⟩
    · rintro (x | ⟨⟩) hx
      · exact hball x hx
      · exact hmem
    · change |((remarkExampleHalf : Icc (0 : ℝ) 1) : ℝ) - 1 / 2| < ε
      simpa [remarkExampleHalf] using hε

/-- Preorder on `Icc (0 : ℝ) 1 ⊕ Unit` ordering `[0, 1]` as usual and making `Sum.inr ()`
isolated. -/
def remarkExampleRel : Icc (0 : ℝ) 1 ⊕ Unit → Icc (0 : ℝ) 1 ⊕ Unit → Prop
  | Sum.inl x, Sum.inl y => (x : ℝ) ≤ (y : ℝ)
  | Sum.inr _, Sum.inr _ => True
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr _, Sum.inl _ => False

@[simp, grind =] lemma remarkExampleRel_inl_inl (x y : Icc (0 : ℝ) 1) :
    remarkExampleRel (Sum.inl x) (Sum.inl y) ↔ (x : ℝ) ≤ (y : ℝ) := Iff.rfl
@[simp, grind =] lemma remarkExampleRel_inr_inr (u v : Unit) :
    remarkExampleRel (Sum.inr u) (Sum.inr v) ↔ True := Iff.rfl
@[simp, grind =] lemma remarkExampleRel_inl_inr (x : Icc (0 : ℝ) 1) (u : Unit) :
    remarkExampleRel (Sum.inl x) (Sum.inr u) ↔ False := Iff.rfl
@[simp, grind =] lemma remarkExampleRel_inr_inl (u : Unit) (x : Icc (0 : ℝ) 1) :
    remarkExampleRel (Sum.inr u) (Sum.inl x) ↔ False := Iff.rfl

/-- Partial utility `v` on `Icc (0 : ℝ) 1 ⊕ Unit` equal to `x` on `[0, 1]` and undefined at
`Sum.inr ()`. -/
noncomputable def remarkExamplePFun : Icc (0 : ℝ) 1 ⊕ Unit →. ℝ :=
  mkPFun (range Sum.inl) fun z ↦ (remarkExampleProj z.1 : ℝ)

/-- Endowed with `remarkExampleTop`, `Icc (0 : ℝ) 1 ⊕ Unit` is a connected topological space. -/
theorem connectedSpace_remarkExample :
    @ConnectedSpace (Icc (0 : ℝ) 1 ⊕ Unit) remarkExampleTop := by
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, isPreconnected_Icc⟩
  rw [@connectedSpace_iff_clopen _ remarkExampleTop]
  refine ⟨⟨Sum.inr ()⟩, fun s hs ↦ ?_⟩
  have hinl : @Continuous _ _ _ remarkExampleTop (Sum.inl : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 ⊕ Unit) :=
    continuous_induced_rng.mpr continuous_id
  have hs0 : IsClopen (Sum.inl ⁻¹' s) :=
    ⟨@IsClosed.preimage _ _ _ remarkExampleTop _ hinl _ hs.1,
      @IsOpen.preimage _ _ _ remarkExampleTop _ hinl _ hs.2⟩
  have hmem (z : Icc (0 : ℝ) 1 ⊕ Unit) : z ∈ s ↔ remarkExampleProj z ∈ Sum.inl ⁻¹' s := by
    obtain ⟨O, _, rfl⟩ := isOpen_induced_iff.mp hs.2; cases z <;> rfl
  exact (isClopen_iff.mp hs0).imp
    (fun he ↦ eq_empty_iff_forall_notMem.mpr fun z hz ↦ by rw [hmem, he] at hz; exact hz)
    fun hu ↦ eq_univ_of_forall fun z ↦ (hmem z).mpr (by rw [hu]; trivial)

/-- The adjoined point `Sum.inr ()` is an isolated point of `remarkExampleRel`. -/
theorem mem_isolatedPoints_remarkExample_inr :
    Sum.inr () ∈ isolatedPoints remarkExampleRel := by
  rw [mem_isolatedPoints_iff, isRelIsolated_iff]
  rintro (x | ⟨⟩) hne
  · exact ⟨by simp, by simp⟩
  · exact (hne rfl).elim

/-- `{remarkExamplePFun}` is a singleton continuous partial Richter–Peleg representation of
`remarkExampleRel`, yet `remarkExampleRel` is not total. -/
theorem isContinuousPartialRichterPelegRep_remarkExample :
    IsPreorder (Icc (0 : ℝ) 1 ⊕ Unit) remarkExampleRel ∧
      @IsContinuousPartialRichterPelegRep _ remarkExampleTop remarkExampleRel {remarkExamplePFun} ∧
      ¬ Std.Total remarkExampleRel := by
  have hrefl : Std.Refl remarkExampleRel := ⟨by rintro (x | ⟨⟩) <;> simp⟩
  have htrans : IsTrans (Icc (0 : ℝ) 1 ⊕ Unit) remarkExampleRel := ⟨fun a b c hab hbc ↦
    match a, b, c, hab, hbc with
    | Sum.inl _, Sum.inl _, Sum.inl _, h1, h2 => le_trans h1 h2
    | Sum.inr _, Sum.inr _, Sum.inr _, _, _ => trivial⟩
  have hpre : IsPreorder (Icc (0 : ℝ) 1 ⊕ Unit) remarkExampleRel := {}
  have hRP : IsPartialRichterPelegRep remarkExampleRel {remarkExamplePFun} := by
    rw [isPartialRichterPelegRep_iff, isPartialMultiUtilityRep_iff]
    refine ⟨⟨hrefl, fun a b hne ↦ ?_⟩, fun a b hsp ↦ ?_⟩
    · rcases a with xa | ⟨⟩ <;> rcases b with xb | ⟨⟩
      · simp only [remarkExampleRel_inl_inl, mem_singleton_iff, exists_eq_left, forall_eq,
          pFunLeAt_iff]
        exact ⟨fun h ↦ ⟨⟨⟨xa, rfl⟩, ⟨xb, rfl⟩, h⟩, fun _ _ ↦ h⟩, fun ⟨⟨_, _, h⟩, _⟩ ↦ h⟩
      · simp only [remarkExampleRel_inl_inr, mem_singleton_iff, exists_eq_left, pFunLeAt_iff,
          false_iff, not_and]; rintro ⟨_, ⟨_, h⟩, _⟩ _; cases h
      · simp only [remarkExampleRel_inr_inl, mem_singleton_iff, exists_eq_left, pFunLeAt_iff,
          false_iff, not_and]; rintro ⟨⟨_, h⟩, _, _⟩ _; cases h
      · exact (hne rfl).elim
    · rcases strictPart_iff.mp hsp with ⟨hab, hnba⟩
      rcases a with xa | ⟨⟩ <;> rcases b with xb | ⟨⟩
      · simp only [remarkExampleRel_inl_inl, not_le] at hab hnba
        simp only [mem_singleton_iff, exists_eq_left, forall_eq, pFunLtAt_iff]
        exact ⟨⟨⟨xa, rfl⟩, ⟨xb, rfl⟩, hnba⟩, fun _ _ ↦ hnba⟩
      · simp at hab
      · simp at hab
      · simp at hnba
  let τS : TopologicalSpace remarkExamplePFun.Dom := remarkExampleTop.induced Subtype.val
  have hcont : @IsContinuousPFun _ _ remarkExampleTop _ remarkExamplePFun :=
    (@isContinuousPFun_iff _ _ remarkExampleTop _).mpr
      (@Continuous.comp _ _ _ τS _ _ _ _ continuous_subtype_val
        (@Continuous.comp _ _ _ τS remarkExampleTop _ _ _
          (continuous_induced_dom (f := remarkExampleProj))
          (continuous_induced_dom (f := Subtype.val))))
  have hntot : ¬ Std.Total remarkExampleRel := fun htot ↦ by
    rcases htot.total (Sum.inl remarkExampleHalf) (Sum.inr ()) with h | h <;> simp at h
  exact ⟨hpre, @isContinuousPartialRichterPelegRep_iff _ remarkExampleTop _ _ |>.mpr
    ⟨hRP, fun u hu ↦ mem_singleton_iff.mp hu ▸ hcont⟩, hntot⟩

private lemma tendsto_const_half_nhds_inr_remarkExampleTop :
    Tendsto (fun _ : ℕ ↦ Sum.inl remarkExampleHalf) atTop
      (@nhds _ remarkExampleTop (Sum.inr ())) :=
  (@tendsto_nhds _ remarkExampleTop).mpr fun _ hs hmem ↦ by
    obtain ⟨_, _, rfl⟩ := isOpen_induced_iff.mp hs; exact Eventually.of_forall fun _ ↦ hmem

/-- `remarkExampleRel` admits no continuous total multi-utility representation in
`remarkExampleTop`. -/
theorem not_exists_continuous_isMultiUtilityRep_remarkExample :
    ¬ ∃ U : Set (Icc (0 : ℝ) 1 ⊕ Unit → ℝ), IsMultiUtility remarkExampleRel U ∧
      ∀ u ∈ U, @Continuous _ _ remarkExampleTop _ u := by
  rintro ⟨U, hU, hUcont⟩
  let c : ℕ → Icc (0 : ℝ) 1 ⊕ Unit := fun _ ↦ Sum.inl remarkExampleHalf
  have hc_inl : Tendsto c atTop (@nhds _ remarkExampleTop (Sum.inl remarkExampleHalf)) :=
    (@tendsto_nhds _ remarkExampleTop).mpr fun _ _ h ↦ Eventually.of_forall fun _ ↦ h
  exact (remarkExampleRel_inl_inr _ _).mp (hU.rel_iff_forall_le.mpr fun u hu ↦
    (tendsto_nhds_unique
      ((@Continuous.tendsto _ _ remarkExampleTop _ _ (hUcont u hu) _).comp hc_inl)
      ((@Continuous.tendsto _ _ remarkExampleTop _ _ (hUcont u hu) _).comp
        tendsto_const_half_nhds_inr_remarkExampleTop)).le)

/-- `remarkExampleRel` admits no upper semicontinuous total multi-utility representation in
`remarkExampleTop` (`main.tex` L960). -/
theorem not_exists_upperSemicontinuous_isMultiUtilityRep_remarkExample :
    ¬ ∃ U : Set (Icc (0 : ℝ) 1 ⊕ Unit → ℝ), IsMultiUtility remarkExampleRel U ∧
      ∀ u ∈ U, @UpperSemicontinuous _ _ remarkExampleTop _ u := by
  rintro ⟨U, hU, hUusc⟩
  refine (remarkExampleRel_inl_inr remarkExampleHalf ()).mp (hU.rel_iff_forall_le.mpr fun u hu ↦ ?_)
  by_contra hlt
  have hev := tendsto_const_half_nhds_inr_remarkExampleTop.eventually
    (hUusc u hu (Sum.inr ()) (u (Sum.inl remarkExampleHalf)) (not_le.mp hlt))
  obtain ⟨_, hn⟩ := hev.exists
  exact lt_irrefl _ hn

/-- `remarkExampleRel` admits no lower semicontinuous total multi-utility representation in
`remarkExampleTop` (`main.tex` L960). -/
theorem not_exists_lowerSemicontinuous_isMultiUtilityRep_remarkExample :
    ¬ ∃ U : Set (Icc (0 : ℝ) 1 ⊕ Unit → ℝ), IsMultiUtility remarkExampleRel U ∧
      ∀ u ∈ U, @LowerSemicontinuous _ _ remarkExampleTop _ u := by
  rintro ⟨U, hU, hUlsc⟩
  refine (remarkExampleRel_inr_inl () remarkExampleHalf).mp (hU.rel_iff_forall_le.mpr fun u hu ↦ ?_)
  by_contra hlt
  have hev := tendsto_const_half_nhds_inr_remarkExampleTop.eventually
    (hUlsc u hu (Sum.inr ()) (u (Sum.inl remarkExampleHalf)) (not_le.mp hlt))
  obtain ⟨_, hn⟩ := hev.exists
  exact lt_irrefl _ hn

end SchmeidlerAndConnectedTotality

end Papers.arxiv_2401_13383
