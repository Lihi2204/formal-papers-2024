module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02244.Entropy.RuzsaCalculus
public import Mathlib.Data.Nat.Log

/-!
# Multidistance Ruzsa Bounds and Linear Dilation Bounds

Formalization of the remaining entropic Ruzsa inequalities from Appendix A of `arXiv:2404.02244`:
- `Proposition \label{ruzsa-calculus}` `\ref{rc-ix}` (`condRuzsaDistRV_add_right_le`),
- `Proposition \label{ruzsa-calculus}` `\ref{rc-x}` (`entropyRV_add_sum_sub_le` `\eqref{kv-1}`,
  `ruzsaDistRV_sum_right_le` `\eqref{ruzsa-2}`),
- `Lemma \label{lem:cool-dist-fact}` (i)–(ii) (`ruzsaDistRV_add_sum_le`,
  `entropyRV_sum_le_add_sum_sub`),
- `Lemma \label{lem-lin}` (i)–(ii) (`entropyRV_sub_zsmul_sub_le_four_mul_abs`,
  `entropyRV_sub_zsmul_sub_le_log`, `entropyRV_sub_zsmul_sub_le_floor_log`).

## Source correspondence
- `main.tex`: `\label{ruzsa-calculus}` `\ref{rc-ix}`, `\ref{rc-x}`,
  `\label{lem:cool-dist-fact}` (i)–(ii), `\label{lem-lin}` (i)–(ii).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_02244

section JointIndepOptionHelpers

variable {Ω κ β : Type*}

/-- Extending a jointly independent tuple `(Y_j)_{j : κ}` by an independent variable `A` at `none`
yields a jointly independent family on `Option κ`. -/
lemma areJointlyIndepRV_option_of_indep [Fintype κ] {P : PMF Ω}
    {A : Ω → β} {Y : κ → Ω → β} (hAY : AreIndepRV P A (fun ω j ↦ Y j ω))
    (hY : AreJointlyIndepRV P Y) :
    AreJointlyIndepRV P (fun k : Option κ ↦ Option.elim k A Y) := by
  classical
  intro g
  have hbij : (P.map fun ω (k : Option κ) ↦ Option.elim k A Y ω) g =
      (P.map fun ω ↦ (A ω, fun j : κ ↦ Y j ω)) (g none, fun j ↦ g (some j)) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    have hiff : g = (fun k : Option κ ↦ Option.elim k A Y ω) ↔
        (g none, fun j : κ ↦ g (some j)) = (A ω, fun j : κ ↦ Y j ω) := by
      refine ⟨fun h ↦ Prod.ext (congrFun h none) (funext fun j ↦ congrFun h (some j)),
        fun h ↦ funext fun k ↦ ?_⟩
      cases k with
      | none => exact (Prod.mk.inj h).1
      | some j => exact congrFun (Prod.mk.inj h).2 j
    by_cases h1 : g = (fun k : Option κ ↦ Option.elim k A Y ω)
    · simp [h1]
    · have h2 : (g none, fun j : κ ↦ g (some j)) ≠ (A ω, fun j : κ ↦ Y j ω) :=
        fun h' ↦ h1 (hiff.mpr h')
      simp [h1, h2]
  rw [hbij, hAY, PMF.prod_apply, hY, Fintype.prod_option]
  rfl

private lemma tsum_pi_pmf {ι : Type*} [Fintype ι] {β : Type*} (q : ι → PMF β) :
    (∑' f : ι → β, ∏ i : ι, q i (f i)) = 1 := by
  revert q
  refine Fintype.induction_empty_option
    (P := fun α _ ↦ ∀ q : α → PMF β, (∑' f : α → β, ∏ i : α, q i (f i)) = 1) ?_ ?_ ?_ ι
  · intro α₁ α₂ inst₂ e ih q
    let : Fintype α₁ := Fintype.ofEquiv α₂ e.symm
    rw [← (Equiv.piCongrLeft (fun _ ↦ β) e).tsum_eq]
    refine (tsum_congr fun f ↦ ?_).trans (ih (q ∘ e))
    exact (Fintype.prod_equiv e _ _ (fun i ↦ by simp [Equiv.piCongrLeft_apply])).symm
  · intro q; simp
  · intro α _ ih q
    rw [← (Equiv.piOptionEquivProd (β := fun _ : Option α ↦ β)).symm.tsum_eq, tsum_prod']
    simp only [Equiv.piOptionEquivProd_symm_apply, Fintype.prod_option, ENNReal.tsum_mul_left,
      ih, mul_one, PMF.tsum_coe]

/-- From `AreJointlyIndepRV P (Sum.elim X Y)`, the left family `X` is jointly independent, the
right family `Y` is jointly independent, and the two tuples are independent of each other. -/
lemma areJointlyIndepRV_sum_elim_decomp {ι : Type*} [Fintype ι] [Fintype κ] {P : PMF Ω}
    {X : ι → Ω → β} {Y : κ → Ω → β} (h : AreJointlyIndepRV P (Sum.elim X Y)) :
    AreJointlyIndepRV P X ∧ AreJointlyIndepRV P Y ∧
      AreIndepRV P (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) := by
  classical
  have hbij : ∀ (fX : ι → β) (fY : κ → β),
      (P.map fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) (fX, fY) =
        (P.map fun ω u ↦ Sum.elim X Y u ω) (Sum.elim fX fY) := fun fX fY ↦ by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    have hiff : (fX, fY) = (fun i ↦ X i ω, fun j ↦ Y j ω) ↔
        Sum.elim fX fY = fun u ↦ Sum.elim X Y u ω := by
      refine ⟨fun h' ↦ funext fun u ↦ ?_,
        fun h' ↦ Prod.ext (funext fun i ↦ congrFun h' (Sum.inl i))
          (funext fun j ↦ congrFun h' (Sum.inr j))⟩
      cases u with
      | inl i => exact congrFun (Prod.mk.inj h').1 i
      | inr j => exact congrFun (Prod.mk.inj h').2 j
    by_cases h' : (fX, fY) = (fun i ↦ X i ω, fun j ↦ Y j ω)
    · simp [h', hiff.mp h']
    · have h'' : Sum.elim fX fY ≠ fun u ↦ Sum.elim X Y u ω := fun he ↦ h' (hiff.mpr he)
      simp [h', h'']
  have hX : AreJointlyIndepRV P X := by
    intro fX
    have h1 : (P.map fun ω i ↦ X i ω) fX =
        ∑' fY : κ → β, (P.map fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) (fX, fY) := by
      have hfst : ((P.map fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)).map Prod.fst) fX =
          (P.map fun ω i ↦ X i ω) fX := by
        rw [PMF.map_comp]; rfl
      rw [← hfst, PMF.map_apply, tsum_prod']
      rw [tsum_eq_single fX (fun a ha ↦ by simp [Ne.symm ha])]
      simp
    rw [h1]
    have htsum : (∑' fY : κ → β, (P.map fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) (fX, fY)) =
        ∑' fY : κ → β, (∏ i : ι, (P.map (X i)) (fX i)) * (∏ j : κ, (P.map (Y j)) (fY j)) := by
      refine tsum_congr fun fY ↦ ?_
      rw [hbij fX fY, h, Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
    rw [htsum, ENNReal.tsum_mul_left, tsum_pi_pmf (fun j ↦ P.map (Y j)), mul_one]
  have hY : AreJointlyIndepRV P Y := by
    intro fY
    have h1 : (P.map fun ω j ↦ Y j ω) fY =
        ∑' fX : ι → β, (P.map fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) (fX, fY) := by
      have hsnd : ((P.map fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)).map Prod.snd) fY =
          (P.map fun ω j ↦ Y j ω) fY := by
        rw [PMF.map_comp]; rfl
      rw [← hsnd, PMF.map_apply, tsum_prod', tsum_comm]
      rw [tsum_eq_single fY (fun b hb ↦ by simp [Ne.symm hb])]
      simp
    rw [h1]
    have htsum : (∑' fX : ι → β, (P.map fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) (fX, fY)) =
        ∑' fX : ι → β, (∏ i : ι, (P.map (X i)) (fX i)) * (∏ j : κ, (P.map (Y j)) (fY j)) := by
      refine tsum_congr fun fX ↦ ?_
      rw [hbij fX fY, h, Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
    rw [htsum, ENNReal.tsum_mul_right, tsum_pi_pmf (fun i ↦ P.map (X i)), one_mul]
  refine ⟨hX, hY, ?_⟩
  rw [areIndepRV_def]
  refine PMF.ext fun ⟨fX, fY⟩ ↦ ?_
  rw [hbij, h, Fintype.prod_sum_type, PMF.prod_apply, hX fX, hY fY]
  simp only [Sum.elim_inl, Sum.elim_inr]

end JointIndepOptionHelpers

section RuzsaConditioningAndSums

variable {Ω Ω₁ Ω₂ G ι : Type*} [AddCommGroup G]

/-- Conditioning on `Y + Z` (`Proposition \ref{ruzsa-calculus}` `\ref{rc-ix}`):
if `Y` and `Z` are independent, then
`d[X; Y | Y + Z] ≤ d[X; Y] + (1/2) * (H[Y + Z] - H[Z])`. -/
theorem condRuzsaDistRV_add_right_le {P₁ : PMF Ω₁} (hP₁ : IsFinSupp P₁)
    {P₂ : PMF Ω₂} (hP₂ : IsFinSupp P₂)
    (X : Ω₁ → G) (Y Z : Ω₂ → G) (hYZ : AreIndepRV P₂ Y Z) :
    condRuzsaDistRV P₁ X P₂ hP₂ Y (fun ω ↦ Y ω + Z ω) ≤
      ruzsaDistRV P₁ X P₂ Y +
        (1 / 2 : ℝ) * (entropyRV P₂ (fun ω ↦ Y ω + Z ω) - entropyRV P₂ Z) := by
  have h1 := condRuzsaDistRV_le_add_half_mutualInfoRV hP₁ X hP₂ Y (fun ω ↦ Y ω + Z ω)
  have hinj : Function.Injective (fun p : G × G ↦ (p.1, p.1 + p.2)) := fun p q h ↦ by
    have h1' : p.1 = q.1 := (Prod.mk.inj h).1
    have h2' : p.1 + p.2 = q.1 + q.2 := (Prod.mk.inj h).2
    exact Prod.ext h1' (add_left_cancel (h1' ▸ h2'))
  have hjoint : entropyRV P₂ (fun ω ↦ (Y ω, Y ω + Z ω)) =
      entropyRV P₂ (fun ω ↦ (Y ω, Z ω)) :=
    entropyRV_comp_of_injOn P₂ hP₂ (X := fun ω ↦ (Y ω, Z ω))
      (f := fun p : G × G ↦ (p.1, p.1 + p.2)) hinj.injOn
  have hmi : mutualInfoRV P₂ Y (fun ω ↦ Y ω + Z ω) =
      entropyRV P₂ (fun ω ↦ Y ω + Z ω) - entropyRV P₂ Z := by
    rw [mutualInfoRV_def, hjoint, hYZ.entropyRV_prod hP₂]
    ring
  linarith

/-- Kaimanovich--Vershik--Madiman inequality (`Proposition \label{ruzsa-calculus}` `\ref{rc-x}`,
`\eqref{kv-1}`): if `X` and `(Y_i)_{i ∈ s}` are jointly independent, then
`H[X + ∑ i ∈ s, Y_i] - H[X] ≤ ∑ i ∈ s, (H[X + Y_i] - H[X])`. -/
theorem entropyRV_add_sum_sub_le {P : PMF Ω} (hP : IsFinSupp P)
    (X : Ω → G) (Y : ι → Ω → G) (s : Finset ι)
    (hInd : AreJointlyIndepRV P (fun k : Option s ↦ Option.elim k X (fun i ↦ Y i.1))) :
    entropyRV P (fun ω ↦ X ω + ∑ i ∈ s, Y i ω) - entropyRV P X ≤
      ∑ i ∈ s, (entropyRV P (fun ω ↦ X ω + Y i ω) - entropyRV P X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let f1 : Unit ⊕ Unit → Ω → G := fun u ↦ match u with
      | Sum.inl () => X
      | Sum.inr () => Y a
    let f2 : s → Ω → G := fun i ↦ Y i.1
    let φ : (Unit ⊕ Unit) ⊕ s → Option (↥(insert a s)) := fun u ↦ match u with
      | Sum.inl (Sum.inl ()) => none
      | Sum.inl (Sum.inr ()) => some ⟨a, Finset.mem_insert_self a s⟩
      | Sum.inr i => some ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    have heq : Sum.elim f1 f2 =
        (fun k : Option (↥(insert a s)) ↦ Option.elim k X (fun i ↦ Y i.1)) ∘ φ := by
      funext u
      rcases u with (⟨⟩ | ⟨⟩) | i <;> rfl
    have hbij : Function.Bijective φ := by
      refine ⟨fun u₁ u₂ hu ↦ ?_, fun k ↦ ?_⟩
      · rcases u₁ with (⟨⟩ | ⟨⟩) | i₁ <;> rcases u₂ with (⟨⟩ | ⟨⟩) | i₂
        · rfl
        · simp [φ] at hu
        · simp [φ] at hu
        · simp [φ] at hu
        · rfl
        · simp only [φ, Option.some.injEq, Subtype.mk.injEq] at hu
          exact absurd (hu ▸ i₂.2) ha
        · simp [φ] at hu
        · simp only [φ, Option.some.injEq, Subtype.mk.injEq] at hu
          exact absurd (hu.symm ▸ i₁.2) ha
        · simp only [φ, Option.some.injEq, Subtype.mk.injEq] at hu
          exact congrArg Sum.inr (Subtype.ext hu)
      · rcases k with _ | ⟨i, hi⟩
        · exact ⟨Sum.inl (Sum.inl ()), rfl⟩
        · by_cases hia : i = a
          · subst hia; exact ⟨Sum.inl (Sum.inr ()), rfl⟩
          · exact ⟨Sum.inr ⟨i, Finset.mem_of_mem_insert_of_ne hi hia⟩, rfl⟩
    have hsplit : AreJointlyIndepRV P (Sum.elim f1 f2) := by
      rw [heq]
      exact hInd.reindex (Equiv.ofBijective φ hbij)
    obtain ⟨hf1, hf2, hf12⟩ := areJointlyIndepRV_sum_elim_decomp hsplit
    have hsub : AreJointlyIndepRV P
        (fun k : Option s ↦ Option.elim k X (fun i ↦ Y i.1)) :=
      areJointlyIndepRV_option_of_indep
        (hf12.comp (fun u ↦ u (Sum.inl ())) id) hf2
    have hXYa : AreIndepRV P X (Y a) := by
      have hf1' : AreJointlyIndepRV P
          (Sum.elim (fun _ : Unit ↦ X) (fun _ : Unit ↦ Y a)) := by
        have heq1 : (Sum.elim (fun _ : Unit ↦ X) (fun _ : Unit ↦ Y a)) = f1 := by
          funext u; rcases u with ⟨⟩ | ⟨⟩ <;> rfl
        rwa [heq1]
      exact (areJointlyIndepRV_sum_elim_decomp hf1').2.2.comp (fun u ↦ u ()) (fun v ↦ v ())
    have hXYaS : AreIndepRV P (fun ω ↦ (X ω, Y a ω)) (fun ω ↦ ∑ i ∈ s, Y i ω) := by
      have hraw := hf12.comp (fun u ↦ (u (Sum.inl ()), u (Sum.inr ())))
        (fun v : s → G ↦ ∑ i : s, v i)
      have heq_s : ((fun v : s → G ↦ ∑ i : s, v i) ∘ fun ω (i : s) ↦ Y i.1 ω) =
          (fun ω ↦ ∑ i ∈ s, Y i ω) := by
        funext ω; exact Finset.sum_coe_sort s (fun i ↦ Y i ω)
      rwa [heq_s] at hraw
    have hX_pair : AreIndepRV P X (fun ω ↦ (Y a ω, ∑ i ∈ s, Y i ω)) :=
      (indep_pair_of_indep_left hXYaS.symm hXYa).comp id Prod.swap
    have hYaS : AreIndepRV P (Y a) (fun ω ↦ ∑ i ∈ s, Y i ω) :=
      hXYaS.comp Prod.snd id
    have hkv2 := entropyRV_add_add_sub_le hP
      (X := X) (Y₁ := Y a) (Y₂ := fun ω ↦ ∑ i ∈ s, Y i ω) hX_pair hYaS
    have hsum_ins : (fun ω ↦ X ω + ∑ i ∈ insert a s, Y i ω) =
        (fun ω ↦ X ω + Y a ω + ∑ i ∈ s, Y i ω) := by
      funext ω; rw [Finset.sum_insert ha, add_assoc]
    rw [hsum_ins, Finset.sum_insert ha]
    linarith [ih hsub]

/-- Second part of `Proposition \label{ruzsa-calculus}` `\ref{rc-x}` (`\eqref{ruzsa-2}`):
if `s` is nonempty and `X` and `(Y_i)_{i ∈ s}` are jointly independent, then
`d[X; ∑ i ∈ s, Y_i] ≤ 2 * ∑ i ∈ s, d[X; Y_i]`. -/
theorem ruzsaDistRV_sum_right_le {P : PMF Ω} (hP : IsFinSupp P)
    (X : Ω → G) (Y : ι → Ω → G) {s : Finset ι} (hs : s.Nonempty)
    (hInd : AreJointlyIndepRV P (fun k : Option s ↦ Option.elim k X (fun i ↦ Y i.1))) :
    ruzsaDistRV P X P (fun ω ↦ ∑ i ∈ s, Y i ω) ≤ 2 * ∑ i ∈ s, ruzsaDistRV P X P (Y i) := by
  classical
  have hkv := entropyRV_add_sum_sub_le hP X Y s hInd
  have hsum0 : AreJointlyIndepRV P
      (Sum.elim (fun _ : Unit ↦ X) (fun i : s ↦ Y i.1)) := by
    let ψ : Unit ⊕ s → Option s := fun u ↦ match u with | Sum.inl () => none | Sum.inr i => some i
    have heq : (Sum.elim (fun _ : Unit ↦ X) (fun i : s ↦ Y i.1)) =
        (fun k : Option s ↦ Option.elim k X (fun i ↦ Y i.1)) ∘ ψ := by
      funext u; rcases u with ⟨⟩ | i <;> rfl
    have hbij : Function.Bijective ψ := by
      refine ⟨fun u₁ u₂ hu ↦ ?_, fun k ↦ ?_⟩
      · rcases u₁ with ⟨⟩ | i₁ <;> rcases u₂ with ⟨⟩ | i₂
        · rfl
        · simp [ψ] at hu
        · simp [ψ] at hu
        · simp only [ψ, Option.some.injEq] at hu; exact congrArg Sum.inr hu
      · rcases k with _ | i
        · exact ⟨Sum.inl (), rfl⟩
        · exact ⟨Sum.inr i, rfl⟩
    rw [heq]
    exact hInd.reindex (Equiv.ofBijective ψ hbij)
  obtain ⟨_, hY_joint, hXY_raw⟩ := areJointlyIndepRV_sum_elim_decomp hsum0
  have hXY_all : AreIndepRV P X (fun ω (i : s) ↦ Y i.1 ω) :=
    hXY_raw.comp (fun u ↦ u ()) id
  have hXsum : AreIndepRV P X (fun ω ↦ ∑ i ∈ s, Y i ω) := by
    have hraw := hXY_all.comp id (fun v : s → G ↦ ∑ i : s, v i)
    have heq_s : ((fun v : s → G ↦ ∑ i : s, v i) ∘ fun ω (i : s) ↦ Y i.1 ω) =
        (fun ω ↦ ∑ i ∈ s, Y i ω) := by
      funext ω; exact Finset.sum_coe_sort s (fun i ↦ Y i ω)
    rwa [heq_s] at hraw
  have hXi : ∀ i ∈ s, AreIndepRV P X (Y i) := fun i hi ↦
    hXY_all.comp id (fun v : s → G ↦ v ⟨i, hi⟩)
  have hlhs_eq : entropyRV P (fun ω ↦ X ω + ∑ i ∈ s, Y i ω) =
      ruzsaDistRV P X P (fun ω ↦ ∑ i ∈ s, Y i ω) +
        (1 / 2 : ℝ) * entropyRV P X + (1 / 2 : ℝ) * entropyRV P (fun ω ↦ ∑ i ∈ s, Y i ω) := by
    rw [ruzsaDistRV_eq_of_indep hXsum]
    ring
  have hrhs_eq : ∀ i ∈ s, entropyRV P (fun ω ↦ X ω + Y i ω) =
      ruzsaDistRV P X P (Y i) + (1 / 2 : ℝ) * entropyRV P X + (1 / 2 : ℝ) * entropyRV P (Y i) := by
    intro i hi
    rw [ruzsaDistRV_eq_of_indep (hXi i hi)]
    ring
  have hY_le_sum : ∀ i ∈ s, entropyRV P (Y i) ≤ entropyRV P (fun ω ↦ ∑ j ∈ s, Y j ω) := by
    intro i hi
    have hsum : AreJointlyIndepRV P
        (Sum.elim (fun _ : Unit ↦ Y i) (fun j : s.erase i ↦ Y j.1)) := by
      let χ : Unit ⊕ s.erase i → s := fun u ↦ match u with
        | Sum.inl () => ⟨i, hi⟩
        | Sum.inr j => ⟨j.1, Finset.mem_of_mem_erase j.2⟩
      have heq : (Sum.elim (fun _ : Unit ↦ Y i) (fun j : s.erase i ↦ Y j.1)) =
          (fun v : s ↦ Y v.1) ∘ χ := by
        funext u; rcases u with ⟨⟩ | j <;> rfl
      have hbij : Function.Bijective χ := by
        refine ⟨fun u₁ u₂ hu ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
        · rcases u₁ with ⟨⟩ | j₁ <;> rcases u₂ with ⟨⟩ | j₂
          · rfl
          · simp only [χ, Subtype.mk.injEq] at hu
            have hne : (j₂ : ι) ≠ i := Finset.ne_of_mem_erase j₂.2
            exact absurd hu.symm hne
          · simp only [χ, Subtype.mk.injEq] at hu
            have hne : (j₁ : ι) ≠ i := Finset.ne_of_mem_erase j₁.2
            exact absurd hu hne
          · simp only [χ, Subtype.mk.injEq] at hu
            exact congrArg Sum.inr (Subtype.ext hu)
        · by_cases hvi : v = i
          · subst hvi; exact ⟨Sum.inl (), rfl⟩
          · exact ⟨Sum.inr ⟨v, Finset.mem_erase.mpr ⟨hvi, hv⟩⟩, rfl⟩
      rw [heq]
      exact hY_joint.reindex (Equiv.ofBijective χ hbij)
    have hYi_rest : AreIndepRV P (Y i) (fun ω ↦ ∑ j ∈ s.erase i, Y j ω) := by
      have hraw := (areJointlyIndepRV_sum_elim_decomp hsum).2.2.comp (fun u ↦ u ())
        (fun w : s.erase i → G ↦ ∑ j : s.erase i, w j)
      have heq_e : ((fun w : s.erase i → G ↦ ∑ j : s.erase i, w j) ∘
          fun ω (j : s.erase i) ↦ Y j.1 ω) = (fun ω ↦ ∑ j ∈ s.erase i, Y j ω) := by
        funext ω; exact Finset.sum_coe_sort (s.erase i) (fun j ↦ Y j ω)
      rwa [heq_e] at hraw
    have hadd := (le_max_left _ _).trans
      (entropyRV_le_entropyRV_add_of_indep hP hYi_rest)
    have hsum_eq : (fun ω ↦ Y i ω + ∑ j ∈ s.erase i, Y j ω) =
        (fun ω ↦ ∑ j ∈ s, Y j ω) := by
      funext ω; exact Finset.add_sum_erase s (fun j ↦ Y j ω) hi
    rwa [hsum_eq] at hadd
  have havg : ∑ i ∈ s, entropyRV P (Y i) ≤
      (s.card : ℝ) * entropyRV P (fun ω ↦ ∑ j ∈ s, Y j ω) := by
    calc ∑ i ∈ s, entropyRV P (Y i) ≤ ∑ _i ∈ s, entropyRV P (fun ω ↦ ∑ j ∈ s, Y j ω) :=
          Finset.sum_le_sum hY_le_sum
      _ = (s.card : ℝ) * entropyRV P (fun ω ↦ ∑ j ∈ s, Y j ω) := by simp
  have hdiff_le : ∀ i ∈ s, (1 / 2 : ℝ) * (entropyRV P (Y i) - entropyRV P X) ≤
      ruzsaDistRV P X P (Y i) := fun i _ ↦ by
    have habs := half_abs_entropyPMF_sub_le_ruzsaDistPMF (hP.map X) (hP.map (Y i))
    have h1 := neg_le_abs (entropyPMF (P.map X) - entropyPMF (P.map (Y i)))
    rw [ruzsaDistRV_def, entropyRV_def, entropyRV_def]
    linarith
  have hscard : (1 : ℝ) ≤ (s.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr hs
  have hkv' : ruzsaDistRV P X P (fun ω ↦ ∑ i ∈ s, Y i ω) +
      (1 / 2 : ℝ) * entropyRV P (fun ω ↦ ∑ i ∈ s, Y i ω) - (1 / 2 : ℝ) * entropyRV P X ≤
      ∑ i ∈ s, (ruzsaDistRV P X P (Y i) + (1 / 2 : ℝ) * entropyRV P (Y i) -
        (1 / 2 : ℝ) * entropyRV P X) := by
    rw [hlhs_eq] at hkv
    have hsum_eq : ∑ i ∈ s, (entropyRV P (fun ω ↦ X ω + Y i ω) - entropyRV P X) =
        ∑ i ∈ s, (ruzsaDistRV P X P (Y i) + (1 / 2 : ℝ) * entropyRV P (Y i) -
          (1 / 2 : ℝ) * entropyRV P X) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hrhs_eq i hi]; ring
    linarith
  have hsum_split : ∑ i ∈ s, (ruzsaDistRV P X P (Y i) + (1 / 2 : ℝ) * entropyRV P (Y i) -
      (1 / 2 : ℝ) * entropyRV P X) =
      (∑ i ∈ s, ruzsaDistRV P X P (Y i)) +
        (1 / 2 : ℝ) * ((∑ i ∈ s, entropyRV P (Y i)) - (s.card : ℝ) * entropyRV P X) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have hsum_diff : (1 / 2 : ℝ) * ((∑ i ∈ s, entropyRV P (Y i)) - (s.card : ℝ) * entropyRV P X) ≤
      ∑ i ∈ s, ruzsaDistRV P X P (Y i) := by
    calc (1 / 2 : ℝ) * ((∑ i ∈ s, entropyRV P (Y i)) - (s.card : ℝ) * entropyRV P X)
        = ∑ i ∈ s, (1 / 2 : ℝ) * (entropyRV P (Y i) - entropyRV P X) := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, ruzsaDistRV P X P (Y i) := Finset.sum_le_sum hdiff_le
  have hcoeff : ((s.card : ℝ) - 1) / (s.card : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hcoeff_nonneg : 0 ≤ ((s.card : ℝ) - 1) / (s.card : ℝ) :=
    div_nonneg (by linarith) (by linarith)
  have hsum_d_nonneg : 0 ≤ ∑ i ∈ s, ruzsaDistRV P X P (Y i) :=
    Finset.sum_nonneg fun i _ ↦ ruzsaDistRV_nonneg hP X hP (Y i)
  have hkey_alg : (1 / 2 : ℝ) * ((∑ i ∈ s, entropyRV P (Y i)) - (s.card : ℝ) * entropyRV P X) -
      (1 / 2 : ℝ) * (entropyRV P (fun ω ↦ ∑ j ∈ s, Y j ω) - entropyRV P X) ≤
      (((s.card : ℝ) - 1) / (s.card : ℝ)) *
        ((1 / 2 : ℝ) * ((∑ i ∈ s, entropyRV P (Y i)) - (s.card : ℝ) * entropyRV P X)) := by
    have hsc0 : (s.card : ℝ) ≠ 0 := by linarith
    have hmul : (s.card : ℝ) *
        ((1 / 2 : ℝ) * ((∑ i ∈ s, entropyRV P (Y i)) - (s.card : ℝ) * entropyRV P X) -
          (1 / 2 : ℝ) * (entropyRV P (fun ω ↦ ∑ j ∈ s, Y j ω) - entropyRV P X)) ≤
        ((s.card : ℝ) - 1) *
          ((1 / 2 : ℝ) * ((∑ i ∈ s, entropyRV P (Y i)) - (s.card : ℝ) * entropyRV P X)) := by
      nlinarith
    calc (1 / 2 : ℝ) * ((∑ i ∈ s, entropyRV P (Y i)) - (s.card : ℝ) * entropyRV P X) -
          (1 / 2 : ℝ) * (entropyRV P (fun ω ↦ ∑ j ∈ s, Y j ω) - entropyRV P X)
        = ((s.card : ℝ) *
            ((1 / 2 : ℝ) * ((∑ i ∈ s, entropyRV P (Y i)) - (s.card : ℝ) * entropyRV P X) -
              (1 / 2 : ℝ) * (entropyRV P (fun ω ↦ ∑ j ∈ s, Y j ω) - entropyRV P X))) /
            (s.card : ℝ) := by field_simp [hsc0]
      _ ≤ (((s.card : ℝ) - 1) *
            ((1 / 2 : ℝ) * ((∑ i ∈ s, entropyRV P (Y i)) - (s.card : ℝ) * entropyRV P X))) /
            (s.card : ℝ) := div_le_div_of_nonneg_right hmul (by linarith)
      _ = (((s.card : ℝ) - 1) / (s.card : ℝ)) *
            ((1 / 2 : ℝ) * ((∑ i ∈ s, entropyRV P (Y i)) - (s.card : ℝ) * entropyRV P X)) := by ring
  nlinarith

end RuzsaConditioningAndSums

section CoolDistFact

variable {Ω G ι κ : Type*} [AddCommGroup G]

/-- `Lemma \label{lem:cool-dist-fact}` (i): if `Y` and `(X_i)_{i ∈ s}` are jointly independent and
`i₀ ∈ s`, then `d[Y; ∑ i ∈ s, X_i] ≤ d[Y; X_{i₀}] + (1/2) * (H[∑ i ∈ s, X_i] - H[X_{i₀}])`. -/
private lemma ruzsaDistRV_add_sum_le_of_indep {P : PMF Ω} (hP : IsFinSupp P)
    (Y : Ω → G) (X : ι → Ω → G) {s : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hInd : AreJointlyIndepRV P (fun k : Option s ↦ Option.elim k Y (fun i ↦ X i.1))) :
    ruzsaDistRV P Y P (fun ω ↦ ∑ i ∈ s, X i ω) ≤
      ruzsaDistRV P Y P (X i₀) +
        (1 / 2 : ℝ) * (entropyRV P (fun ω ↦ ∑ i ∈ s, X i ω) - entropyRV P (X i₀)) := by
  classical
  let f1 : Unit ⊕ Unit → Ω → G := fun u ↦ match u with
    | Sum.inl () => Y
    | Sum.inr () => X i₀
  let f2 : s.erase i₀ → Ω → G := fun j ↦ X j.1
  let φ : (Unit ⊕ Unit) ⊕ s.erase i₀ → Option s := fun u ↦ match u with
    | Sum.inl (Sum.inl ()) => none
    | Sum.inl (Sum.inr ()) => some ⟨i₀, hi₀⟩
    | Sum.inr j => some ⟨j.1, Finset.mem_of_mem_erase j.2⟩
  have heq : Sum.elim f1 f2 =
      (fun k : Option s ↦ Option.elim k Y (fun i ↦ X i.1)) ∘ φ := by
    funext u; rcases u with (⟨⟩ | ⟨⟩) | j <;> rfl
  have hbij : Function.Bijective φ := by
    refine ⟨fun u₁ u₂ hu ↦ ?_, fun k ↦ ?_⟩
    · rcases u₁ with (⟨⟩ | ⟨⟩) | j₁ <;> rcases u₂ with (⟨⟩ | ⟨⟩) | j₂
      · rfl
      · simp [φ] at hu
      · simp [φ] at hu
      · simp [φ] at hu
      · rfl
      · simp only [φ, Option.some.injEq, Subtype.mk.injEq] at hu
        have hne : (j₂ : ι) ≠ i₀ := Finset.ne_of_mem_erase j₂.2
        exact absurd hu.symm hne
      · simp [φ] at hu
      · simp only [φ, Option.some.injEq, Subtype.mk.injEq] at hu
        have hne : (j₁ : ι) ≠ i₀ := Finset.ne_of_mem_erase j₁.2
        exact absurd hu hne
      · simp only [φ, Option.some.injEq, Subtype.mk.injEq] at hu
        exact congrArg Sum.inr (Subtype.ext hu)
    · rcases k with _ | ⟨i, hi⟩
      · exact ⟨Sum.inl (Sum.inl ()), rfl⟩
      · by_cases hii : i = i₀
        · subst hii; exact ⟨Sum.inl (Sum.inr ()), rfl⟩
        · exact ⟨Sum.inr ⟨i, Finset.mem_erase.mpr ⟨hii, hi⟩⟩, rfl⟩
  have hsplit : AreJointlyIndepRV P (Sum.elim f1 f2) := by
    rw [heq]
    exact hInd.reindex (Equiv.ofBijective φ hbij)
  obtain ⟨hf1, _, hf12⟩ := areJointlyIndepRV_sum_elim_decomp hsplit
  have hYX₀ : AreIndepRV P Y (X i₀) := by
    have hf1' : AreJointlyIndepRV P
        (Sum.elim (fun _ : Unit ↦ Y) (fun _ : Unit ↦ X i₀)) := by
      have heq1 : (Sum.elim (fun _ : Unit ↦ Y) (fun _ : Unit ↦ X i₀)) = f1 := by
        funext u; rcases u with ⟨⟩ | ⟨⟩ <;> rfl
      rwa [heq1]
    exact (areJointlyIndepRV_sum_elim_decomp hf1').2.2.comp (fun u ↦ u ()) (fun v ↦ v ())
  have hX₀Y_rest : AreIndepRV P (fun ω ↦ (X i₀ ω, Y ω)) (fun ω ↦ ∑ j ∈ s.erase i₀, X j ω) := by
    have hraw := hf12.comp (fun u ↦ (u (Sum.inr ()), u (Sum.inl ())))
      (fun v : s.erase i₀ → G ↦ ∑ j : s.erase i₀, v j)
    have heq_e : ((fun v : s.erase i₀ → G ↦ ∑ j : s.erase i₀, v j) ∘
        fun ω (j : s.erase i₀) ↦ X j.1 ω) = (fun ω ↦ ∑ j ∈ s.erase i₀, X j ω) := by
      funext ω; exact Finset.sum_coe_sort (s.erase i₀) (fun j ↦ X j ω)
    rwa [heq_e] at hraw
  have hX₀_pair2 : AreIndepRV P (X i₀) (fun ω ↦ (Y ω, ∑ j ∈ s.erase i₀, X j ω)) :=
    (indep_pair_of_indep_left hX₀Y_rest.symm hYX₀.symm).comp id Prod.swap
  have hY_rest : AreIndepRV P Y (fun ω ↦ ∑ j ∈ s.erase i₀, X j ω) := by
    have hraw := hf12.comp (fun u ↦ u (Sum.inl ()))
      (fun v : s.erase i₀ → G ↦ ∑ j : s.erase i₀, v j)
    have heq_e : ((fun v : s.erase i₀ → G ↦ ∑ j : s.erase i₀, v j) ∘
        fun ω (j : s.erase i₀) ↦ X j.1 ω) = (fun ω ↦ ∑ j ∈ s.erase i₀, X j ω) := by
      funext ω; exact Finset.sum_coe_sort (s.erase i₀) (fun j ↦ X j ω)
    rwa [heq_e] at hraw
  have hkv2 := entropyRV_add_add_sub_le hP
    (X := X i₀) (Y₁ := Y) (Y₂ := fun ω ↦ ∑ j ∈ s.erase i₀, X j ω)
    hX₀_pair2 hY_rest
  have hYX_all : AreIndepRV P Y (fun ω ↦ ∑ i ∈ s, X i ω) := by
    have hsum0 : AreJointlyIndepRV P
        (Sum.elim (fun _ : Unit ↦ Y) (fun i : s ↦ X i.1)) := by
      let ψ : Unit ⊕ s → Option s := fun u ↦ match u with | Sum.inl () => none | Sum.inr i => some i
      have heq0 : (Sum.elim (fun _ : Unit ↦ Y) (fun i : s ↦ X i.1)) =
          (fun k : Option s ↦ Option.elim k Y (fun i ↦ X i.1)) ∘ ψ := by
        funext u; rcases u with ⟨⟩ | i <;> rfl
      have hbij0 : Function.Bijective ψ := by
        refine ⟨fun u₁ u₂ hu ↦ ?_, fun k ↦ ?_⟩
        · rcases u₁ with ⟨⟩ | i₁ <;> rcases u₂ with ⟨⟩ | i₂
          · rfl
          · simp [ψ] at hu
          · simp [ψ] at hu
          · simp only [ψ, Option.some.injEq] at hu; exact congrArg Sum.inr hu
        · rcases k with _ | i
          · exact ⟨Sum.inl (), rfl⟩
          · exact ⟨Sum.inr i, rfl⟩
      rw [heq0]
      exact hInd.reindex (Equiv.ofBijective ψ hbij0)
    have hraw := (areJointlyIndepRV_sum_elim_decomp hsum0).2.2.comp (fun u ↦ u ())
      (fun v : s → G ↦ ∑ i : s, v i)
    have heq_s : ((fun v : s → G ↦ ∑ i : s, v i) ∘ fun ω (i : s) ↦ X i.1 ω) =
        (fun ω ↦ ∑ i ∈ s, X i ω) := by
      funext ω; exact Finset.sum_coe_sort s (fun i ↦ X i ω)
    rwa [heq_s] at hraw
  have heq1 : entropyRV P (fun ω ↦ X i₀ ω + Y ω + ∑ j ∈ s.erase i₀, X j ω) =
      entropyRV P (fun ω ↦ Y ω + ∑ i ∈ s, X i ω) := by
    congr 1; funext ω
    have hs : X i₀ ω + ∑ j ∈ s.erase i₀, X j ω = ∑ i ∈ s, X i ω :=
      Finset.add_sum_erase s (fun i ↦ X i ω) hi₀
    calc X i₀ ω + Y ω + ∑ j ∈ s.erase i₀, X j ω
        = (X i₀ ω + ∑ j ∈ s.erase i₀, X j ω) + Y ω := add_right_comm _ _ _
      _ = Y ω + ∑ i ∈ s, X i ω := by rw [hs, add_comm]
  have heq2 : entropyRV P (fun ω ↦ X i₀ ω + Y ω) =
      entropyRV P (fun ω ↦ Y ω + X i₀ ω) := by
    congr 1; funext ω; exact add_comm _ _
  have heq3 : entropyRV P (fun ω ↦ X i₀ ω + ∑ j ∈ s.erase i₀, X j ω) =
      entropyRV P (fun ω ↦ ∑ i ∈ s, X i ω) := by
    congr 1; funext ω; exact Finset.add_sum_erase s (fun i ↦ X i ω) hi₀
  rw [heq1, heq2, heq3] at hkv2
  rw [ruzsaDistRV_eq_of_indep hYX_all, ruzsaDistRV_eq_of_indep hYX₀]
  linarith

/-- `Lemma \label{lem:cool-dist-fact}` (i): if `(X_i)_{i ∈ s}` are jointly independent and
`i₀ ∈ s`, then for any further random variable `Y`,
`d[Y; ∑ i ∈ s, X_i] ≤ d[Y; X_{i₀}] + (1/2) * (H[∑ i ∈ s, X_i] - H[X_{i₀}])`. -/
theorem ruzsaDistRV_add_sum_le {Ω₁ Ω₂ : Type*}
    {P₁ : PMF Ω₁} (hP₁ : IsFinSupp P₁) (Y : Ω₁ → G)
    {P₂ : PMF Ω₂} (hP₂ : IsFinSupp P₂) (X : ι → Ω₂ → G)
    {s : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hX : AreJointlyIndepRV P₂ (fun i : s ↦ X i.1)) :
    ruzsaDistRV P₁ Y P₂ (fun ω ↦ ∑ i ∈ s, X i ω) ≤
      ruzsaDistRV P₁ Y P₂ (X i₀) +
        (1 / 2 : ℝ) * (entropyRV P₂ (fun ω ↦ ∑ i ∈ s, X i ω) - entropyRV P₂ (X i₀)) := by
  let Q := P₁.prod P₂
  have hQ : IsFinSupp Q := hP₁.prod hP₂
  have hQfst : Q.map Prod.fst = P₁ := map_fst_prod_pmf P₁ P₂
  have hQsnd : Q.map Prod.snd = P₂ := map_snd_prod_pmf P₁ P₂
  let Y' : Ω₁ × Ω₂ → G := fun u ↦ Y u.1
  let X' : ι → Ω₁ × Ω₂ → G := fun i u ↦ X i u.2
  have hfst_snd : AreIndepRV Q Prod.fst Prod.snd := by
    rw [areIndepRV_def, hQfst, hQsnd]
    exact PMF.map_id Q
  have hY'_X' : AreIndepRV Q Y' (fun u (i : s) ↦ X' i.1 u) :=
    hfst_snd.comp Y (fun ω (i : s) ↦ X i.1 ω)
  have hX'_joint : AreJointlyIndepRV Q (fun i : s ↦ X' i.1) := by
    intro f
    have hmap1 : (Q.map fun u (i : s) ↦ X' i.1 u) = P₂.map fun ω (i : s) ↦ X i.1 ω := by
      have hc : (fun u : Ω₁ × Ω₂ ↦ fun i : s ↦ X' i.1 u) =
          (fun ω (i : s) ↦ X i.1 ω) ∘ Prod.snd := rfl
      rw [hc, ← PMF.map_comp, hQsnd]
    have hmap2 : ∀ i : s, Q.map (X' i.1) = P₂.map (X i.1) := fun i ↦ by
      have hc : X' i.1 = X i.1 ∘ Prod.snd := rfl
      rw [hc, ← PMF.map_comp, hQsnd]
    rw [hmap1, hX f]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hmap2 i]
  have hInd : AreJointlyIndepRV Q (fun k : Option s ↦ Option.elim k Y' (fun i ↦ X' i.1)) :=
    areJointlyIndepRV_option_of_indep hY'_X' hX'_joint
  have hbound := ruzsaDistRV_add_sum_le_of_indep hQ Y' X' hi₀ hInd
  have hmapY : Q.map Y' = P₁.map Y := by
    have hc : Y' = Y ∘ Prod.fst := rfl
    rw [hc, ← PMF.map_comp, hQfst]
  have hmapXsum : Q.map (fun ω ↦ ∑ i ∈ s, X' i ω) = P₂.map (fun ω ↦ ∑ i ∈ s, X i ω) := by
    have hc : (fun ω : Ω₁ × Ω₂ ↦ ∑ i ∈ s, X' i ω) =
        (fun ω ↦ ∑ i ∈ s, X i ω) ∘ Prod.snd := rfl
    rw [hc, ← PMF.map_comp, hQsnd]
  have hmapXi₀ : Q.map (X' i₀) = P₂.map (X i₀) := by
    have hc : X' i₀ = X i₀ ∘ Prod.snd := rfl
    rw [hc, ← PMF.map_comp, hQsnd]
  rw [ruzsaDistRV_eq_of_map_eq hmapY hmapXsum, ruzsaDistRV_eq_of_map_eq hmapY hmapXi₀,
    entropyRV_eq_of_map_eq hmapXsum, entropyRV_eq_of_map_eq hmapXi₀] at hbound
  exact hbound

/-- `Lemma \label{lem:cool-dist-fact}` (ii): if `(X_i)_{i ∈ s}` and `(Y_j)_{j ∈ t}` are jointly
independent and `f : κ → ι` maps `t` into `s`, then
`H[∑ j ∈ t, Y_j] ≤ H[∑ i ∈ s, X_i] + ∑ j ∈ t, (H[Y_j - X_{f(j)}] - H[X_{f(j)}])`. -/
theorem entropyRV_sum_le_add_sum_sub {P : PMF Ω} (hP : IsFinSupp P)
    (X : ι → Ω → G) (Y : κ → Ω → G)
    {s : Finset ι} {t : Finset κ} (f : κ → ι) (hf : ∀ j ∈ t, f j ∈ s)
    (hInd : AreJointlyIndepRV P (Sum.elim (fun i : s ↦ X i.1) (fun j : t ↦ Y j.1))) :
    entropyRV P (fun ω ↦ ∑ j ∈ t, Y j ω) ≤
      entropyRV P (fun ω ↦ ∑ i ∈ s, X i ω) +
        ∑ j ∈ t, (entropyRV P (fun ω ↦ Y j ω - X (f j) ω) - entropyRV P (X (f j))) := by
  classical
  obtain ⟨hX_joint, hY_joint, hXY_ind⟩ := areJointlyIndepRV_sum_elim_decomp hInd
  let W : Ω → G := fun ω ↦ ∑ i ∈ s, X i ω
  let Z : Ω → G := fun ω ↦ ∑ j ∈ t, Y j ω
  have hWZ : AreIndepRV P Z (fun ω ↦ -W ω) := by
    have hraw := hXY_ind.symm.comp (fun v : t → G ↦ ∑ j : t, v j)
      (fun u : s → G ↦ -∑ i : s, u i)
    have heq1 : ((fun v : t → G ↦ ∑ j : t, v j) ∘ fun ω (j : t) ↦ Y j.1 ω) = Z := by
      funext ω; exact Finset.sum_coe_sort t (fun j ↦ Y j ω)
    have heq2 : ((fun u : s → G ↦ -∑ i : s, u i) ∘ fun ω (i : s) ↦ X i.1 ω) =
        (fun ω ↦ -W ω) := by
      funext ω; dsimp only [Function.comp_apply, W]; congr 1
      exact Finset.sum_coe_sort s (fun i ↦ X i ω)
    rwa [heq1, heq2] at hraw
  have hZ_le : entropyRV P Z ≤ entropyRV P (fun ω ↦ -W ω + Z ω) := by
    have h1 := (le_max_left _ _).trans (entropyRV_le_entropyRV_add_of_indep hP hWZ)
    have hfun : (fun ω ↦ Z ω + (-W ω)) = (fun ω ↦ -W ω + Z ω) := by
      funext ω; exact add_comm _ _
    rwa [hfun] at h1
  have hWY_ind : AreJointlyIndepRV P
      (fun k : Option t ↦ Option.elim k (fun ω ↦ -W ω) (fun j ↦ Y j.1)) := by
    have h1 : AreIndepRV P (fun ω ↦ -W ω) (fun ω (j : t) ↦ Y j.1 ω) := by
      have hraw := hXY_ind.comp (fun u : s → G ↦ -∑ i : s, u i) id
      have heq1 : ((fun u : s → G ↦ -∑ i : s, u i) ∘ fun ω (i : s) ↦ X i.1 ω) =
          (fun ω ↦ -W ω) := by
        funext ω; dsimp only [Function.comp_apply, W]; congr 1
        exact Finset.sum_coe_sort s (fun i ↦ X i ω)
      rwa [heq1] at hraw
    exact areJointlyIndepRV_option_of_indep h1 hY_joint
  have hkv := entropyRV_add_sum_sub_le hP (fun ω ↦ -W ω) Y t hWY_ind
  have hnegW : entropyRV P (fun ω ↦ -W ω) = entropyRV P W := entropyRV_neg P W
  have hterm : ∀ j ∈ t,
      entropyRV P (fun ω ↦ -W ω + Y j ω) - entropyRV P (fun ω ↦ -W ω) ≤
        entropyRV P (fun ω ↦ Y j ω - X (f j) ω) - entropyRV P (X (f j)) := by
    intro j hj
    have hnegX_joint : AreJointlyIndepRV P (fun i : s ↦ fun ω ↦ -X i.1 ω) := by
      intro g
      have heq_g : (P.map fun ω (i : s) ↦ -X i.1 ω) g =
          (P.map fun ω (i : s) ↦ X i.1 ω) (fun i ↦ -g i) := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        have hiff : g = (fun i : s ↦ -X i.1 ω) ↔ (fun i : s ↦ -g i) = (fun i : s ↦ X i.1 ω) :=
          ⟨fun h ↦ funext fun i ↦ by rw [congrFun h i, neg_neg],
           fun h ↦ funext fun i ↦ by rw [← congrFun h i, neg_neg]⟩
        by_cases h1 : g = (fun i : s ↦ -X i.1 ω)
        · have h2 := hiff.mp h1; simp [h1]
        · have h2 : (fun i : s ↦ -g i) ≠ (fun i : s ↦ X i.1 ω) := fun he ↦ h1 (hiff.mpr he)
          simp [h1, h2]
      rw [heq_g, hX_joint]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hneg_i : (P.map (fun ω ↦ -X i.1 ω)) (g i) = (P.map (X i.1)) (-g i) := by
        rw [PMF.map_apply (fun ω ↦ -X i.1 ω) P (g i), PMF.map_apply (X i.1) P (-g i)]
        refine tsum_congr fun ω ↦ ?_
        by_cases h1 : g i = -X i.1 ω
        · simp [h1]
        · have h2 : -g i ≠ X i.1 ω := fun he ↦ h1 (by rw [← he, neg_neg])
          simp [h1, h2]
      rw [hneg_i]
    have hcool := ruzsaDistRV_add_sum_le hP (Y j) hP (fun i ω ↦ -X i ω) (hf j hj) hnegX_joint
    have hsum_neg : (fun ω ↦ ∑ i ∈ s, -X i ω) = (fun ω ↦ -W ω) := by
      funext ω; simp [W, Finset.sum_neg_distrib]
    have hYj_negW : AreIndepRV P (Y j) (fun ω ↦ -W ω) := by
      have hraw := hXY_ind.symm.comp (fun v : t → G ↦ v ⟨j, hj⟩)
        (fun u : s → G ↦ -∑ i : s, u i)
      have heq_s : ((fun u : s → G ↦ -∑ i : s, u i) ∘ fun ω (i : s) ↦ X i.1 ω) =
          (fun ω ↦ -W ω) := by
        funext ω; dsimp only [Function.comp_apply, W]; congr 1
        exact Finset.sum_coe_sort s (fun i ↦ X i ω)
      rwa [heq_s] at hraw
    have hYj_negXfj : AreIndepRV P (Y j) (fun ω ↦ -X (f j) ω) :=
      hXY_ind.symm.comp (fun v : t → G ↦ v ⟨j, hj⟩) (fun u : s → G ↦ -u ⟨f j, hf j hj⟩)
    rw [hsum_neg, ruzsaDistRV_eq_of_indep hYj_negW, ruzsaDistRV_eq_of_indep hYj_negXfj] at hcool
    have h1 : entropyRV P (fun ω ↦ -W ω + Y j ω) =
        entropyRV P (fun ω ↦ Y j ω + (-W ω)) := by
      congr 1; funext ω; exact add_comm _ _
    have hsub : entropyRV P (fun ω ↦ Y j ω - X (f j) ω) =
        entropyRV P (fun ω ↦ Y j ω + (-X (f j) ω)) := by
      congr 1; funext ω; exact sub_eq_add_neg _ _
    have hnegXfj : entropyRV P (fun ω ↦ -X (f j) ω) = entropyRV P (X (f j)) :=
      entropyRV_neg P (X (f j))
    rw [hnegXfj] at hcool
    rw [h1, hnegW, hsub]
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  change entropyRV P Z ≤ entropyRV P W +
    ∑ j ∈ t, (entropyRV P (fun ω ↦ Y j ω - X (f j) ω) - entropyRV P (X (f j)))
  linarith

/-- Additive companion to `entropyRV_sum_le_add_sum_sub` (`Lemma \label{lem:cool-dist-fact}` (ii)
applied to `-X_i`): if `(X_i)_{i ∈ s}` and `(Y_j)_{j ∈ t}` are jointly independent and `f : κ → ι`
maps `t` into `s`, then
`H[∑ j ∈ t, Y_j] ≤ H[∑ i ∈ s, X_i] + ∑ j ∈ t, (H[Y_j + X_{f(j)}] - H[X_{f(j)}])`. -/
theorem entropyRV_sum_le_add_sum_add {P : PMF Ω} (hP : IsFinSupp P)
    (X : ι → Ω → G) (Y : κ → Ω → G)
    {s : Finset ι} {t : Finset κ} (f : κ → ι) (hf : ∀ j ∈ t, f j ∈ s)
    (hInd : AreJointlyIndepRV P (Sum.elim (fun i : s ↦ X i.1) (fun j : t ↦ Y j.1))) :
    entropyRV P (fun ω ↦ ∑ j ∈ t, Y j ω) ≤
      entropyRV P (fun ω ↦ ∑ i ∈ s, X i ω) +
        ∑ j ∈ t, (entropyRV P (fun ω ↦ Y j ω + X (f j) ω) - entropyRV P (X (f j))) := by
  classical
  have hInd_neg : AreJointlyIndepRV P
      (Sum.elim (fun i : s ↦ fun ω ↦ -X i.1 ω) (fun j : t ↦ Y j.1)) := by
    intro g
    let g' : s ⊕ t → G := fun u ↦ match u with
      | Sum.inl i => -g (Sum.inl i)
      | Sum.inr j => g (Sum.inr j)
    have hmap_eq : (P.map fun ω (u : s ⊕ t) ↦
        Sum.elim (fun i : s ↦ fun ω' ↦ -X i.1 ω') (fun j : t ↦ Y j.1) u ω) g =
        (P.map fun ω (u : s ⊕ t) ↦
          Sum.elim (fun i : s ↦ X i.1) (fun j : t ↦ Y j.1) u ω) g' := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      have hiff : (g = fun u : s ⊕ t ↦
          Sum.elim (fun i : s ↦ fun ω' ↦ -X i.1 ω') (fun j : t ↦ Y j.1) u ω) ↔
          (g' = fun u : s ⊕ t ↦
            Sum.elim (fun i : s ↦ X i.1) (fun j : t ↦ Y j.1) u ω) := by
        refine ⟨fun h ↦ funext fun u ↦ ?_, fun h ↦ funext fun u ↦ ?_⟩
        · rcases u with i | j
          · simp [g', congrFun h (Sum.inl i)]
          · exact congrFun h (Sum.inr j)
        · rcases u with i | j
          · have hi := congrFun h (Sum.inl i)
            dsimp [g'] at hi ⊢
            rw [← hi, neg_neg]
          · exact congrFun h (Sum.inr j)
      by_cases h1 : g = fun u : s ⊕ t ↦
          Sum.elim (fun i : s ↦ fun ω' ↦ -X i.1 ω') (fun j : t ↦ Y j.1) u ω
      · have h2 := hiff.mp h1; simp [h1, h2]
      · have h2 : g' ≠ fun u : s ⊕ t ↦
            Sum.elim (fun i : s ↦ X i.1) (fun j : t ↦ Y j.1) u ω := fun he ↦ h1 (hiff.mpr he)
        simp [h1, h2]
    rw [hmap_eq, hInd g']
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rcases u with i | j
    · dsimp [g']
      rw [PMF.map_apply (fun ω ↦ -X i.1 ω) P (g (Sum.inl i)),
        PMF.map_apply (X i.1) P (-g (Sum.inl i))]
      refine tsum_congr fun ω ↦ ?_
      by_cases h1 : g (Sum.inl i) = -X i.1 ω
      · simp [h1]
      · have h2 : -g (Sum.inl i) ≠ X i.1 ω := fun he ↦ h1 (by rw [← he, neg_neg])
        simp [h1, h2]
    · rfl
  have h := entropyRV_sum_le_add_sum_sub hP (fun i ω ↦ -X i ω) Y f hf hInd_neg
  have hsum_neg : entropyRV P (fun ω ↦ ∑ i ∈ s, -X i ω) =
      entropyRV P (fun ω ↦ ∑ i ∈ s, X i ω) := by
    have heq : (fun ω ↦ ∑ i ∈ s, -X i ω) = (fun ω ↦ -∑ i ∈ s, X i ω) := by
      funext ω; exact Finset.sum_neg_distrib (fun i ↦ X i ω)
    rw [heq, entropyRV_neg]
  have hterms : ∀ j ∈ t,
      entropyRV P (fun ω ↦ Y j ω - -X (f j) ω) - entropyRV P (fun ω ↦ -X (f j) ω) =
        entropyRV P (fun ω ↦ Y j ω + X (f j) ω) - entropyRV P (X (f j)) := by
    intro j _
    rw [entropyRV_neg]
    congr 2
    funext ω
    exact sub_neg_eq_add _ _
  rw [hsum_neg, Finset.sum_congr rfl hterms] at h
  exact h

end CoolDistFact

section LinearDilates

variable {Ω G : Type*} [AddCommGroup G]

omit [AddCommGroup G] in
private lemma prod_prod_marginals_indep (pX pY : PMF G) :
    ((pX.prod pX).prod pY).map (fun ω : (G × G) × G ↦ ω.1.1) = pX ∧
    ((pX.prod pX).prod pY).map (fun ω : (G × G) × G ↦ ω.1.2) = pX ∧
    ((pX.prod pX).prod pY).map (fun ω : (G × G) × G ↦ ω.2) = pY ∧
    AreIndepRV ((pX.prod pX).prod pY) Prod.fst Prod.snd ∧
    AreIndepRV ((pX.prod pX).prod pY) (fun ω ↦ ω.1.1) (fun ω ↦ ω.1.2) := by
  have hX₀ : ((pX.prod pX).prod pY).map (fun ω : (G × G) × G ↦ ω.1.1) = pX := by
    have h1 : (fun ω : (G × G) × G ↦ ω.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [h1, ← PMF.map_comp, map_fst_prod_pmf, map_fst_prod_pmf]
  have hX₁ : ((pX.prod pX).prod pY).map (fun ω : (G × G) × G ↦ ω.1.2) = pX := by
    have h1 : (fun ω : (G × G) × G ↦ ω.1.2) = Prod.snd ∘ Prod.fst := rfl
    rw [h1, ← PMF.map_comp, map_fst_prod_pmf, map_snd_prod_pmf]
  have hY₀ : ((pX.prod pX).prod pY).map (fun ω : (G × G) × G ↦ ω.2) = pY :=
    map_snd_prod_pmf (pX.prod pX) pY
  have h_fst_snd : AreIndepRV ((pX.prod pX).prod pY) Prod.fst Prod.snd := by
    rw [areIndepRV_def, map_fst_prod_pmf, map_snd_prod_pmf]
    exact PMF.map_id _
  have hX₀X₁ : AreIndepRV ((pX.prod pX).prod pY) (fun ω ↦ ω.1.1) (fun ω ↦ ω.1.2) := by
    rw [areIndepRV_def, hX₀, hX₁]
    have h1 : (fun ω : (G × G) × G ↦ (ω.1.1, ω.1.2)) = Prod.fst := rfl
    rw [h1, map_fst_prod_pmf]
  exact ⟨hX₀, hX₁, hY₀, h_fst_snd, hX₀X₁⟩

/-- Recurrence step `± 1` in `Lemma \label{lem-lin}` (`\eqref{eq:ineq1}` and `\eqref{f-recur-1}`):
for independent `X, Y`, `H[X - (a ± 1) • Y] - H[X] ≤ (H[X - a • Y] - H[X]) + 4 * d[X; Y]`. -/
private lemma entropyPMF_sub_zsmul_step_one {pX pY : PMF G} (hpX : IsFinSupp pX)
    (hpY : IsFinSupp pY) (a : ℤ) :
    entropyRV (pX.prod pY) (fun u ↦ u.1 - (a + 1) • u.2) - entropyPMF pX ≤
      (entropyRV (pX.prod pY) (fun u ↦ u.1 - a • u.2) - entropyPMF pX) +
        4 * ruzsaDistPMF pX pY ∧
    entropyRV (pX.prod pY) (fun u ↦ u.1 - (a - 1) • u.2) - entropyPMF pX ≤
      (entropyRV (pX.prod pY) (fun u ↦ u.1 - a • u.2) - entropyPMF pX) +
        4 * ruzsaDistPMF pX pY := by
  set Q := (pX.prod pX).prod pY
  have hQ : IsFinSupp Q := (hpX.prod hpX).prod hpY
  let X₀ : (G × G) × G → G := fun ω ↦ ω.1.1
  let X₁ : (G × G) × G → G := fun ω ↦ ω.1.2
  let Y₀ : (G × G) × G → G := fun ω ↦ ω.2
  obtain ⟨hX₀, hX₁, hY₀, h_fst_snd, hX₀X₁⟩ :
      Q.map X₀ = pX ∧ Q.map X₁ = pX ∧ Q.map Y₀ = pY ∧
      AreIndepRV Q Prod.fst Prod.snd ∧ AreIndepRV Q X₀ X₁ :=
    prod_prod_marginals_indep pX pY
  have hX₀Y₀ : AreIndepRV Q X₀ Y₀ := h_fst_snd.comp Prod.fst id
  have hX₁Y₀ : AreIndepRV Q X₁ Y₀ := h_fst_snd.comp Prod.snd id
  have hY₀_pair : AreIndepRV Q Y₀ (fun ω ↦ (X₀ ω, X₁ ω)) := h_fst_snd.symm
  have hX₀_pair : AreIndepRV Q X₀ (fun ω ↦ (X₁ ω, Y₀ ω)) :=
    (indep_pair_of_indep_left hY₀_pair hX₀X₁).comp id (fun u : G × G ↦ (u.2, u.1))
  have hX₁_rest : AreIndepRV Q X₁ (fun ω ↦ (X₀ ω, Y₀ ω)) :=
    indep_pair_of_indep_left hX₀_pair hX₁Y₀
  have hnegpY : Q.map (fun ω ↦ -Y₀ ω) = pY.map Neg.neg := by
    have h1 : (fun ω : (G × G) × G ↦ -Y₀ ω) = Neg.neg ∘ Y₀ := rfl
    rw [h1, ← PMF.map_comp, hY₀]
  have h4_sub : entropyRV Q (fun ω ↦ X₀ ω - Y₀ ω - X₁ ω) - entropyPMF pX ≤
      4 * ruzsaDistPMF pX pY := by
    have hnegX₀_X₁ : AreIndepRV Q (fun ω ↦ -X₀ ω) X₁ :=
      hX₀X₁.comp Neg.neg id
    have hkv := entropyRV_add_add_sub_le hQ
      (X := Y₀) (Y₁ := fun ω ↦ -X₀ ω) (Y₂ := X₁)
      (hY₀_pair.comp id fun u : G × G ↦ (-u.1, u.2)) hnegX₀_X₁
    have heq_lhs : entropyRV Q (fun ω ↦ Y₀ ω + (-X₀ ω) + X₁ ω) =
        entropyRV Q (fun ω ↦ X₀ ω - Y₀ ω - X₁ ω) := by
      have hf : (fun ω : (G × G) × G ↦ Y₀ ω + (-X₀ ω) + X₁ ω) =
          Neg.neg ∘ (fun ω ↦ X₀ ω - Y₀ ω - X₁ ω) := by
        funext ω; simp only [Function.comp_apply, sub_eq_add_neg, neg_add_rev, neg_neg]; abel
      rw [hf]
      exact entropyRV_neg Q _
    have heq_1 : entropyRV Q (fun ω ↦ Y₀ ω + (-X₀ ω)) =
        ruzsaDistPMF pX (pY.map Neg.neg) + (1 / 2 : ℝ) * entropyPMF pX +
          (1 / 2 : ℝ) * entropyPMF pY := by
      have hX₀_negY₀ : AreIndepRV Q X₀ (fun ω ↦ -Y₀ ω) := hX₀Y₀.comp id Neg.neg
      have hf : (fun ω : (G × G) × G ↦ Y₀ ω + (-X₀ ω)) =
          (fun ω ↦ -(X₀ ω + (-Y₀ ω))) := by
        funext ω; simp [neg_add_rev]
      have hd1 := ruzsaDistRV_eq_of_indep (X := X₀) (Y := fun ω ↦ -Y₀ ω) hX₀_negY₀
      rw [hf, entropyRV_neg]
      rw [ruzsaDistRV_def] at hd1
      simp_rw [entropyRV_def] at hd1 ⊢
      rw [hX₀, hnegpY, entropyPMF_map_neg] at hd1
      linarith
    have heq_2 : entropyRV Q (fun ω ↦ Y₀ ω + X₁ ω) =
        ruzsaDistPMF pX pY + (1 / 2 : ℝ) * entropyPMF pX + (1 / 2 : ℝ) * entropyPMF pY := by
      have hf : (fun ω : (G × G) × G ↦ Y₀ ω + X₁ ω) = (fun ω ↦ X₁ ω + Y₀ ω) := by
        funext ω; exact add_comm _ _
      have hd2 := ruzsaDistRV_eq_of_indep (X := X₁) (Y := Y₀) hX₁Y₀
      rw [hf]
      rw [ruzsaDistRV_def] at hd2
      simp_rw [entropyRV_def] at hd2 ⊢
      rw [hX₁, hY₀] at hd2
      linarith
    have hd_neg : ruzsaDistPMF pX (pY.map Neg.neg) ≤ 3 * ruzsaDistPMF pX pY :=
      ruzsaDistPMF_neg_right_le_three_mul hpX hpY
    have hY₀_ent : entropyRV Q Y₀ = entropyPMF pY := by rw [entropyRV_def, hY₀]
    rw [heq_lhs, heq_1, heq_2, hY₀_ent] at hkv
    linarith
  have h4_add : entropyRV Q (fun ω ↦ X₀ ω + Y₀ ω - X₁ ω) - entropyPMF pX ≤
      4 * ruzsaDistPMF pX pY := by
    have hQ_swap : Q.map (fun ω : (G × G) × G ↦ (Prod.swap ω.1, ω.2)) = Q := by
      refine PMF.ext fun ω ↦ ?_
      rw [PMF.map_apply, tsum_eq_single (Prod.swap ω.1, ω.2) (fun v hv ↦ by
        simp only [ite_eq_right_iff]
        intro h
        exfalso; apply hv; ext <;> simp_all)]
      simp [Q, PMF.prod_apply, mul_comm]
    have h1 : (fun ω : (G × G) × G ↦ X₀ ω + Y₀ ω - X₁ ω) =
        (fun ω : (G × G) × G ↦ -(X₀ ω - Y₀ ω - X₁ ω)) ∘
          (fun ω : (G × G) × G ↦ (Prod.swap ω.1, ω.2)) := by
      funext ω
      dsimp only [Function.comp_apply, X₀, X₁, Y₀, Prod.swap]
      simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
      abel
    have hent_eq : entropyRV Q (fun ω ↦ X₀ ω + Y₀ ω - X₁ ω) =
        entropyRV Q (fun ω ↦ X₀ ω - Y₀ ω - X₁ ω) := by
      rw [entropyRV_def, h1, ← PMF.map_comp, hQ_swap, ← entropyRV_def]
      exact entropyRV_neg Q (fun ω ↦ X₀ ω - Y₀ ω - X₁ ω)
    rw [hent_eq]
    exact h4_sub
  have hrc5_plus := entropyRV_sub_le_of_indep_right hQ
    (X := fun ω ↦ X₀ ω - Y₀ ω) (Y := X₁) (Z := fun ω ↦ a • Y₀ ω)
    (hX₁_rest.symm.comp (fun u : G × G ↦ (u.1 - u.2, a • u.2)) id)
  have hrc5_minus := entropyRV_sub_le_of_indep_right hQ
    (X := fun ω ↦ X₀ ω + Y₀ ω) (Y := X₁) (Z := fun ω ↦ a • Y₀ ω)
    (hX₁_rest.symm.comp (fun u : G × G ↦ (u.1 + u.2, a • u.2)) id)
  have hmap_a : Q.map (fun ω ↦ X₁ ω - a • Y₀ ω) =
      (pX.prod pY).map (fun u ↦ u.1 - a • u.2) := by
    have h1 : (fun ω ↦ X₁ ω - a • Y₀ ω) =
        (fun u : G × G ↦ u.1 - a • u.2) ∘ (fun ω ↦ (X₁ ω, Y₀ ω)) := rfl
    rw [h1, ← PMF.map_comp, hX₁Y₀, hX₁, hY₀]
  have hmap_plus : Q.map (fun ω ↦ (X₀ ω - Y₀ ω) - a • Y₀ ω) =
      (pX.prod pY).map (fun u ↦ u.1 - (a + 1) • u.2) := by
    have h1 : (fun ω ↦ (X₀ ω - Y₀ ω) - a • Y₀ ω) =
        (fun u : G × G ↦ u.1 - (a + 1) • u.2) ∘ (fun ω ↦ (X₀ ω, Y₀ ω)) := by
      funext ω; simp [add_zsmul, sub_sub, add_comm]
    rw [h1, ← PMF.map_comp, hX₀Y₀, hX₀, hY₀]
  have hmap_minus : Q.map (fun ω ↦ (X₀ ω + Y₀ ω) - a • Y₀ ω) =
      (pX.prod pY).map (fun u ↦ u.1 - (a - 1) • u.2) := by
    have h1 : (fun ω ↦ (X₀ ω + Y₀ ω) - a • Y₀ ω) =
        (fun u : G × G ↦ u.1 - (a - 1) • u.2) ∘ (fun ω ↦ (X₀ ω, Y₀ ω)) := by
      funext ω
      dsimp only [Function.comp_apply]
      rw [sub_zsmul, one_zsmul]
      abel
    rw [h1, ← PMF.map_comp, hX₀Y₀, hX₀, hY₀]
  have hX₁_ent : entropyRV Q X₁ = entropyPMF pX := by rw [entropyRV_def, hX₁]
  refine ⟨?_, ?_⟩
  · have h1 : entropyRV Q (fun ω ↦ (X₀ ω - Y₀ ω) - a • Y₀ ω) =
        entropyRV (pX.prod pY) (fun u ↦ u.1 - (a + 1) • u.2) := by
      rw [entropyRV_def, entropyRV_def, hmap_plus]
    have h2 : entropyRV Q (fun ω ↦ X₁ ω - a • Y₀ ω) =
        entropyRV (pX.prod pY) (fun u ↦ u.1 - a • u.2) := by
      rw [entropyRV_def, entropyRV_def, hmap_a]
    linarith
  · have h1 : entropyRV Q (fun ω ↦ (X₀ ω + Y₀ ω) - a • Y₀ ω) =
        entropyRV (pX.prod pY) (fun u ↦ u.1 - (a - 1) • u.2) := by
      rw [entropyRV_def, entropyRV_def, hmap_minus]
    have h2 : entropyRV Q (fun ω ↦ X₁ ω - a • Y₀ ω) =
        entropyRV (pX.prod pY) (fun u ↦ u.1 - a • u.2) := by
      rw [entropyRV_def, entropyRV_def, hmap_a]
    linarith

/-- Helper: `H[X - X'] - H[X] = d[X; -X]` for independent copies of `pX`. -/
private lemma entropyRV_prod_sub_self_eq (pX : PMF G) :
    entropyRV (pX.prod pX) (fun u ↦ u.1 - u.2) - entropyPMF pX =
      ruzsaDistPMF pX (pX.map Neg.neg) := by
  have hind : AreIndepRV (pX.prod pX) Prod.fst (fun u : G × G ↦ -u.2) := by
    have h0 : AreIndepRV (pX.prod pX) Prod.fst Prod.snd := by
      rw [areIndepRV_def, map_fst_prod_pmf, map_snd_prod_pmf]
      exact PMF.map_id (pX.prod pX)
    exact h0.comp id Neg.neg
  have hdist := ruzsaDistRV_eq_of_indep hind
  have hmap2 : (pX.prod pX).map (fun u : G × G ↦ -u.2) = pX.map Neg.neg := by
    have hf : (fun u : G × G ↦ -u.2) = Neg.neg ∘ Prod.snd := rfl
    rw [hf, ← PMF.map_comp, map_snd_prod_pmf]
  rw [ruzsaDistRV_def, map_fst_prod_pmf, hmap2] at hdist
  have hsub : (fun u : G × G ↦ u.1 - u.2) = (fun u : G × G ↦ u.1 + (-u.2)) := by
    funext u; exact sub_eq_add_neg _ _
  have hent1 : entropyRV (pX.prod pX) Prod.fst = entropyPMF pX := by
    rw [entropyRV_def, map_fst_prod_pmf]
  have hent2 : entropyRV (pX.prod pX) (fun u : G × G ↦ -u.2) = entropyPMF pX := by
    rw [entropyRV_def, hmap2, entropyPMF_map_neg]
  rw [← hsub, hent1, hent2] at hdist
  linarith only [hdist]

/-- Auxiliary self-doubling bound `H[X - 2 • X'] - H[X] ≤ 6 * d[X; Y]` (`main.tex:1135-1146`). -/
private lemma entropyPMF_sub_two_zsmul_self_le {pX pY : PMF G} (hpX : IsFinSupp pX)
    (hpY : IsFinSupp pY) :
    entropyRV (pX.prod pX) (fun u ↦ u.1 - (2 : ℤ) • u.2) - entropyPMF pX ≤
      6 * ruzsaDistPMF pX pY := by
  let Q := (pX.prod pX).prod pX
  have hQ : IsFinSupp Q := (hpX.prod hpX).prod hpX
  let X₀ : (G × G) × G → G := fun ω ↦ ω.1.1
  let X₁ : (G × G) × G → G := fun ω ↦ ω.1.2
  let X₂ : (G × G) × G → G := fun ω ↦ ω.2
  obtain ⟨hX₀, hX₁, hX₂, h_fst_snd, hX₀X₁⟩ :
      Q.map X₀ = pX ∧ Q.map X₁ = pX ∧ Q.map X₂ = pX ∧
      AreIndepRV Q Prod.fst Prod.snd ∧ AreIndepRV Q X₀ X₁ :=
    prod_prod_marginals_indep pX pX
  have hX₀X₂ : AreIndepRV Q X₀ X₂ := h_fst_snd.comp Prod.fst id
  have hX₁X₂ : AreIndepRV Q X₁ X₂ := h_fst_snd.comp Prod.snd id
  have hX₀_pair : AreIndepRV Q X₀ (fun ω ↦ (X₁ ω, X₂ ω)) :=
    (indep_pair_of_indep_left h_fst_snd.symm hX₀X₁).comp id (fun u : G × G ↦ (u.2, u.1))
  have hkv := entropyRV_add_add_sub_le hQ
    (X := X₀) (Y₁ := fun ω ↦ -X₁ ω) (Y₂ := fun ω ↦ -X₂ ω)
    (hX₀_pair.comp id fun u : G × G ↦ (-u.1, -u.2))
    (hX₁X₂.comp Neg.neg Neg.neg)
  have hrc5 := entropyRV_sub_le_of_indep_right hQ
    (X := fun ω ↦ X₀ ω - X₁ ω) (Y := X₂) (Z := X₁)
    (h_fst_snd.comp (fun u : G × G ↦ (u.1 - u.2, u.2)) id)
  have heq_kv_lhs : entropyRV Q (fun ω ↦ X₀ ω + -X₁ ω + -X₂ ω) =
      entropyRV Q (fun ω ↦ X₀ ω - X₁ ω - X₂ ω) := by
    congr 1; funext ω; simp [sub_eq_add_neg]
  have heq_01 : entropyRV Q (fun ω ↦ X₀ ω + -X₁ ω) =
      entropyRV (pX.prod pX) (fun u ↦ u.1 - u.2) := by
    have h1 : (fun ω ↦ X₀ ω + -X₁ ω) = (fun u : G × G ↦ u.1 - u.2) ∘ (fun ω ↦ (X₀ ω, X₁ ω)) := by
      funext ω; exact (sub_eq_add_neg _ _).symm
    rw [entropyRV_def, entropyRV_def, h1, ← PMF.map_comp, hX₀X₁, hX₀, hX₁]
  have heq_02 : entropyRV Q (fun ω ↦ X₀ ω + -X₂ ω) =
      entropyRV (pX.prod pX) (fun u ↦ u.1 - u.2) := by
    have h1 : (fun ω ↦ X₀ ω + -X₂ ω) = (fun u : G × G ↦ u.1 - u.2) ∘ (fun ω ↦ (X₀ ω, X₂ ω)) := by
      funext ω; exact (sub_eq_add_neg _ _).symm
    rw [entropyRV_def, entropyRV_def, h1, ← PMF.map_comp, hX₀X₂, hX₀, hX₂]
  have heq_21 : entropyRV Q (fun ω ↦ X₂ ω - X₁ ω) =
      entropyRV (pX.prod pX) (fun u ↦ u.1 - u.2) := by
    have h1 : (fun ω ↦ X₂ ω - X₁ ω) = (fun u : G × G ↦ u.1 - u.2) ∘ (fun ω ↦ (X₂ ω, X₁ ω)) := rfl
    rw [entropyRV_def, entropyRV_def, h1, ← PMF.map_comp, hX₁X₂.symm, hX₂, hX₁]
  have heq_double : entropyRV Q (fun ω ↦ (X₀ ω - X₁ ω) - X₁ ω) =
      entropyRV (pX.prod pX) (fun u ↦ u.1 - (2 : ℤ) • u.2) := by
    have h1 : (fun ω ↦ (X₀ ω - X₁ ω) - X₁ ω) =
        (fun u : G × G ↦ u.1 - (2 : ℤ) • u.2) ∘ (fun ω ↦ (X₀ ω, X₁ ω)) := by
      funext ω; dsimp only [Function.comp_apply]; rw [two_zsmul, sub_sub]
    rw [entropyRV_def, entropyRV_def, h1, ← PMF.map_comp, hX₀X₁, hX₀, hX₁]
  have hX₀_ent : entropyRV Q X₀ = entropyPMF pX := by rw [entropyRV_def, hX₀]
  have hX₂_ent : entropyRV Q X₂ = entropyPMF pX := by rw [entropyRV_def, hX₂]
  have hdXX := entropyRV_prod_sub_self_eq pX
  have hd_two := ruzsaDistPMF_neg_self_le_two_mul hpX hpY
  rw [heq_kv_lhs, heq_01, heq_02, hX₀_ent] at hkv
  rw [heq_double, heq_21, hX₂_ent] at hrc5
  linarith only [hkv, hrc5, hdXX, hd_two]

/-- Doubling step `2 * a` in `Lemma \label{lem-lin}` (`\eqref{eq:ineq2}` and `\eqref{f-recur-2}`):
for independent `X, Y`, `H[X - (2 * a) • Y] - H[X] ≤ (H[X - a • Y] - H[X]) + 6 * d[X; Y]`. -/
private lemma entropyPMF_sub_zsmul_step_two {pX pY : PMF G} (hpX : IsFinSupp pX)
    (hpY : IsFinSupp pY) (a : ℤ) :
    entropyRV (pX.prod pY) (fun u ↦ u.1 - (2 * a) • u.2) - entropyPMF pX ≤
      (entropyRV (pX.prod pY) (fun u ↦ u.1 - a • u.2) - entropyPMF pX) +
        6 * ruzsaDistPMF pX pY := by
  have h2X := entropyPMF_sub_two_zsmul_self_le hpX hpY
  let Q := (pX.prod pX).prod pY
  have hQ : IsFinSupp Q := (hpX.prod hpX).prod hpY
  let X₀ : (G × G) × G → G := fun ω ↦ ω.1.1
  let X₁ : (G × G) × G → G := fun ω ↦ ω.1.2
  let Y₀ : (G × G) × G → G := fun ω ↦ ω.2
  obtain ⟨hX₀, hX₁, hY₀, h_fst_snd, hX₀X₁⟩ :
      Q.map X₀ = pX ∧ Q.map X₁ = pX ∧ Q.map Y₀ = pY ∧
      AreIndepRV Q Prod.fst Prod.snd ∧ AreIndepRV Q X₀ X₁ :=
    prod_prod_marginals_indep pX pY
  have hX₀Y₀ : AreIndepRV Q X₀ Y₀ := h_fst_snd.comp Prod.fst id
  have hX₁Y₀ : AreIndepRV Q X₁ Y₀ := h_fst_snd.comp Prod.snd id
  have hX₀_pair : AreIndepRV Q X₀ (fun ω ↦ (X₁ ω, Y₀ ω)) :=
    (indep_pair_of_indep_left h_fst_snd.symm hX₀X₁).comp id (fun u : G × G ↦ (u.2, u.1))
  have hX₁_rest : AreIndepRV Q X₁ (fun ω ↦ (X₀ ω, Y₀ ω)) :=
    indep_pair_of_indep_left hX₀_pair hX₁Y₀
  have hrc5 := entropyRV_sub_le_of_indep_right hQ
    (X := X₀) (Y := fun ω ↦ (2 : ℤ) • X₁ ω) (Z := fun ω ↦ (2 * a) • Y₀ ω)
    (hX₁_rest.symm.comp (fun u : G × G ↦ (u.1, (2 * a) • u.2)) (fun x : G ↦ (2 : ℤ) • x))
  let U : (G × G) × G → G := fun ω ↦ X₁ ω - a • Y₀ ω
  let V : (G × G) × G → G := fun ω ↦ (2 : ℤ) • (X₁ ω - a • Y₀ ω)
  let W : (G × G) × G → G := fun ω ↦ a • Y₀ ω
  have hsubmod := condMutualInfoRV_nonneg_of_isFinSupp hQ U W V
  rw [condMutualInfoRV_eq_joint Q] at hsubmod
  have hUV : entropyRV Q (fun ω ↦ (U ω, V ω)) = entropyRV Q U := by
    have hinj : Function.Injective (fun x : G ↦ (x, (2 : ℤ) • x)) :=
      fun x y h ↦ (Prod.mk.inj h).1
    have hf : (fun ω ↦ (U ω, V ω)) = (fun x : G ↦ (x, (2 : ℤ) • x)) ∘ U := rfl
    rw [hf]
    exact entropyRV_comp_of_injOn Q hQ (f := fun x : G ↦ (x, (2 : ℤ) • x)) hinj.injOn
  have hWV : entropyRV Q (fun ω ↦ (W ω, V ω)) = entropyRV Q (fun ω ↦ (W ω, (2 : ℤ) • X₁ ω)) := by
    have hinj : Function.Injective (fun p : G × G ↦ (p.1, p.2 - (2 : ℤ) • p.1)) := fun p q h ↦ by
      have h1 : p.1 = q.1 := (Prod.mk.inj h).1
      have h2 : p.2 - (2 : ℤ) • p.1 = q.2 - (2 : ℤ) • q.1 := (Prod.mk.inj h).2
      exact Prod.ext h1 (sub_left_inj.mp (h1 ▸ h2))
    have hf : (fun ω ↦ (W ω, V ω)) =
        (fun p : G × G ↦ (p.1, p.2 - (2 : ℤ) • p.1)) ∘ (fun ω ↦ (W ω, (2 : ℤ) • X₁ ω)) := by
      funext ω; simp [V, W, smul_sub]
    rw [hf]
    exact entropyRV_comp_of_injOn Q hQ (f := fun p : G × G ↦ (p.1, p.2 - (2 : ℤ) • p.1)) hinj.injOn
  have hUWV : entropyRV Q (fun ω ↦ ((U ω, W ω), V ω)) = entropyRV Q (fun ω ↦ (X₁ ω, W ω)) := by
    have hinj : Function.Injective
        (fun p : G × G ↦ ((p.1 - p.2, p.2), (2 : ℤ) • (p.1 - p.2))) := fun p q h ↦ by
      have h2 : p.2 = q.2 := (Prod.mk.inj (Prod.mk.inj h).1).2
      have h1 : p.1 - p.2 = q.1 - q.2 := (Prod.mk.inj (Prod.mk.inj h).1).1
      exact Prod.ext (sub_left_inj.mp (h2 ▸ h1)) h2
    have hf : (fun ω ↦ ((U ω, W ω), V ω)) =
        (fun p : G × G ↦ ((p.1 - p.2, p.2), (2 : ℤ) • (p.1 - p.2))) ∘
          (fun ω ↦ (X₁ ω, W ω)) := rfl
    rw [hf]
    exact entropyRV_comp_of_injOn Q hQ
      (f := fun p : G × G ↦ ((p.1 - p.2, p.2), (2 : ℤ) • (p.1 - p.2))) hinj.injOn
  have hW_2X₁ : AreIndepRV Q W (fun ω ↦ (2 : ℤ) • X₁ ω) :=
    hX₁Y₀.symm.comp (fun y ↦ a • y) (fun x ↦ (2 : ℤ) • x)
  have hX₁_W : AreIndepRV Q X₁ W := hX₁Y₀.comp id (fun y ↦ a • y)
  rw [hUV, hWV, hUWV, hW_2X₁.entropyRV_prod hQ, hX₁_W.entropyRV_prod hQ] at hsubmod
  have hV_eq : entropyRV Q V = entropyRV Q (fun ω ↦ (2 : ℤ) • X₁ ω - (2 * a) • Y₀ ω) := by
    congr 1; funext ω; simp [V, smul_sub, mul_smul]
  have hmap_01 : Q.map (fun ω ↦ X₀ ω - (2 : ℤ) • X₁ ω) =
      (pX.prod pX).map (fun u ↦ u.1 - (2 : ℤ) • u.2) := by
    have h1 : (fun ω ↦ X₀ ω - (2 : ℤ) • X₁ ω) =
        (fun u : G × G ↦ u.1 - (2 : ℤ) • u.2) ∘ (fun ω ↦ (X₀ ω, X₁ ω)) := rfl
    rw [h1, ← PMF.map_comp, hX₀X₁, hX₀, hX₁]
  have hmap_02 : Q.map (fun ω ↦ X₀ ω - (2 * a) • Y₀ ω) =
      (pX.prod pY).map (fun u ↦ u.1 - (2 * a) • u.2) := by
    have h1 : (fun ω ↦ X₀ ω - (2 * a) • Y₀ ω) =
        (fun u : G × G ↦ u.1 - (2 * a) • u.2) ∘ (fun ω ↦ (X₀ ω, Y₀ ω)) := rfl
    rw [h1, ← PMF.map_comp, hX₀Y₀, hX₀, hY₀]
  have hmap_12 : Q.map U = (pX.prod pY).map (fun u ↦ u.1 - a • u.2) := by
    have h1 : U = (fun u : G × G ↦ u.1 - a • u.2) ∘ (fun ω ↦ (X₁ ω, Y₀ ω)) := rfl
    rw [h1, ← PMF.map_comp, hX₁Y₀, hX₁, hY₀]
  have hX₁_ent : entropyRV Q X₁ = entropyPMF pX := by rw [entropyRV_def, hX₁]
  have h1' : entropyRV Q (fun ω ↦ X₀ ω - (2 : ℤ) • X₁ ω) =
      entropyRV (pX.prod pX) (fun u ↦ u.1 - (2 : ℤ) • u.2) := by
    rw [entropyRV_def, entropyRV_def, hmap_01]
  have h2' : entropyRV Q (fun ω ↦ X₀ ω - (2 * a) • Y₀ ω) =
      entropyRV (pX.prod pY) (fun u ↦ u.1 - (2 * a) • u.2) := by
    rw [entropyRV_def, entropyRV_def, hmap_02]
  have h3' : entropyRV Q U = entropyRV (pX.prod pY) (fun u ↦ u.1 - a • u.2) := by
    rw [entropyRV_def, entropyRV_def, hmap_12]
  clear hQ hX₀ hX₁ hY₀ h_fst_snd hX₀X₁ hX₀Y₀ hX₁Y₀ hX₀_pair hX₁_rest hUV hWV hUWV hW_2X₁
    hX₁_W hmap_01 hmap_02 hmap_12
  linarith

/-- `Lemma \label{lem-lin}` (i): for independent `G`-valued random variables `X, Y` and any `a : ℤ`,
`H[X - a • Y] - H[X] ≤ 4 * |a| * d[X; Y]`. -/
theorem entropyRV_sub_zsmul_sub_le_four_mul_abs {P : PMF Ω} (hP : IsFinSupp P)
    (X Y : Ω → G) (hXY : AreIndepRV P X Y) (a : ℤ) :
    entropyRV P (fun ω ↦ X ω - a • Y ω) - entropyRV P X ≤
      4 * (a.natAbs : ℝ) * ruzsaDistRV P X P Y := by
  let pX := P.map X
  let pY := P.map Y
  have hpX : IsFinSupp pX := hP.map X
  have hpY : IsFinSupp pY := hP.map Y
  let M : ℕ → ℝ := fun n ↦
    max (entropyRV (pX.prod pY) (fun u ↦ u.1 - (n : ℤ) • u.2) - entropyPMF pX)
      (entropyRV (pX.prod pY) (fun u ↦ u.1 + (n : ℤ) • u.2) - entropyPMF pX)
  have hM : ∀ n : ℕ, M n ≤ 4 * (n : ℝ) * ruzsaDistPMF pX pY := by
    intro n
    induction n with
    | zero =>
      have h0 : (fun u : G × G ↦ u.1 - ((0 : ℕ) : ℤ) • u.2) = Prod.fst := by funext u; simp
      have h0' : (fun u : G × G ↦ u.1 + ((0 : ℕ) : ℤ) • u.2) = Prod.fst := by funext u; simp
      have hfst : entropyRV (pX.prod pY) Prod.fst = entropyPMF pX := by
        rw [entropyRV_def, map_fst_prod_pmf]
      dsimp only [M]
      rw [h0, h0', hfst, sub_self, max_self]
      norm_num
    | succ n ih =>
      have hplus := (entropyPMF_sub_zsmul_step_one hpX hpY (n : ℤ)).1
      have hminus := (entropyPMF_sub_zsmul_step_one hpX hpY (-(n : ℤ))).2
      have heq1 : (fun u : G × G ↦ u.1 - ((n + 1 : ℕ) : ℤ) • u.2) =
          (fun u : G × G ↦ u.1 - ((n : ℤ) + 1) • u.2) := by
        funext u; norm_num
      have heq2 : (fun u : G × G ↦ u.1 + ((n + 1 : ℕ) : ℤ) • u.2) =
          (fun u : G × G ↦ u.1 - (-(n : ℤ) - 1) • u.2) := by
        funext u; push_cast; simp [add_zsmul, sub_eq_add_neg]; abel
      have heq3 : (fun u : G × G ↦ u.1 - (-(n : ℤ)) • u.2) =
          (fun u : G × G ↦ u.1 + (n : ℤ) • u.2) := by
        funext u; simp [sub_eq_add_neg]
      rw [heq3] at hminus
      have hle1 : entropyRV (pX.prod pY) (fun u ↦ u.1 - (n : ℤ) • u.2) - entropyPMF pX ≤ M n :=
        le_max_left _ _
      have hle2 : entropyRV (pX.prod pY) (fun u ↦ u.1 + (n : ℤ) • u.2) - entropyPMF pX ≤ M n :=
        le_max_right _ _
      have hsucc : M (n + 1) ≤ M n + 4 * ruzsaDistPMF pX pY := by
        unfold M
        rw [heq1, heq2]
        exact max_le (by linarith) (by linarith)
      push_cast
      linarith
  have hmap_eq : entropyRV P (fun ω ↦ X ω - a • Y ω) =
      entropyRV (pX.prod pY) (fun u ↦ u.1 - a • u.2) := by
    have h1 : (fun ω ↦ X ω - a • Y ω) =
        (fun u : G × G ↦ u.1 - a • u.2) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
    rw [entropyRV_def, entropyRV_def, h1, ← PMF.map_comp, hXY]
  have hX_eq : entropyRV P X = entropyPMF pX := entropyRV_def P X
  have hd_eq : ruzsaDistRV P X P Y = ruzsaDistPMF pX pY := ruzsaDistRV_def P X P Y
  rw [hmap_eq, hX_eq, hd_eq]
  rcases Int.natAbs_eq a with ha | ha
  · calc entropyRV (pX.prod pY) (fun u ↦ u.1 - a • u.2) - entropyPMF pX
        = entropyRV (pX.prod pY) (fun u ↦ u.1 - (a.natAbs : ℤ) • u.2) - entropyPMF pX := by
            congr 2; funext u; rw [← ha]
      _ ≤ M a.natAbs := le_max_left _ _
      _ ≤ 4 * (a.natAbs : ℝ) * ruzsaDistPMF pX pY := hM a.natAbs
  · calc entropyRV (pX.prod pY) (fun u ↦ u.1 - a • u.2) - entropyPMF pX
        = entropyRV (pX.prod pY) (fun u ↦ u.1 + (a.natAbs : ℤ) • u.2) - entropyPMF pX := by
            congr 2; funext u; rw [ha]; simp [sub_eq_add_neg]
      _ ≤ M a.natAbs := le_max_right _ _
      _ ≤ 4 * (a.natAbs : ℝ) * ruzsaDistPMF pX pY := hM a.natAbs

/-- `Lemma \label{lem-lin}` (ii) (`\eqref{crude-bukh}`): for independent `G`-valued random
variables `X, Y` and any `a : ℤ`,
`H[X - a • Y] - H[X] ≤ (4 + 10 * Nat.log 2 a.natAbs) * d[X; Y]`. -/
theorem entropyRV_sub_zsmul_sub_le_log {P : PMF Ω} (hP : IsFinSupp P)
    (X Y : Ω → G) (hXY : AreIndepRV P X Y) (a : ℤ) :
    entropyRV P (fun ω ↦ X ω - a • Y ω) - entropyRV P X ≤
      (4 + 10 * (Nat.log 2 a.natAbs : ℝ)) * ruzsaDistRV P X P Y := by
  let pX := P.map X
  let pY := P.map Y
  have hpX : IsFinSupp pX := hP.map X
  have hpY : IsFinSupp pY := hP.map Y
  have hd_nonneg : 0 ≤ ruzsaDistPMF pX pY := ruzsaDistPMF_nonneg hpX hpY
  let M : ℕ → ℝ := fun n ↦
    max (entropyRV (pX.prod pY) (fun u ↦ u.1 - (n : ℤ) • u.2) - entropyPMF pX)
      (entropyRV (pX.prod pY) (fun u ↦ u.1 + (n : ℤ) • u.2) - entropyPMF pX)
  have hM0 : M 0 = 0 := by
    have h0 : (fun u : G × G ↦ u.1 - ((0 : ℕ) : ℤ) • u.2) = Prod.fst := by funext u; simp
    have h0' : (fun u : G × G ↦ u.1 + ((0 : ℕ) : ℤ) • u.2) = Prod.fst := by funext u; simp
    have hfst : entropyRV (pX.prod pY) Prod.fst = entropyPMF pX := by
      rw [entropyRV_def, map_fst_prod_pmf]
    dsimp only [M]
    rw [h0, h0', hfst, sub_self, max_self]
  have hM_step1 : ∀ n : ℕ, M (n + 1) ≤ M n + 4 * ruzsaDistPMF pX pY := by
    intro n
    have hplus := (entropyPMF_sub_zsmul_step_one hpX hpY (n : ℤ)).1
    have hminus := (entropyPMF_sub_zsmul_step_one hpX hpY (-(n : ℤ))).2
    have heq1 : (fun u : G × G ↦ u.1 - ((n + 1 : ℕ) : ℤ) • u.2) =
        (fun u : G × G ↦ u.1 - ((n : ℤ) + 1) • u.2) := by
      funext u; norm_num
    have heq2 : (fun u : G × G ↦ u.1 + ((n + 1 : ℕ) : ℤ) • u.2) =
        (fun u : G × G ↦ u.1 - (-(n : ℤ) - 1) • u.2) := by
      funext u; push_cast; simp [add_zsmul, sub_eq_add_neg]; abel
    have heq3 : (fun u : G × G ↦ u.1 - (-(n : ℤ)) • u.2) =
        (fun u : G × G ↦ u.1 + (n : ℤ) • u.2) := by
      funext u; simp [sub_eq_add_neg]
    rw [heq3] at hminus
    have hle1 : entropyRV (pX.prod pY) (fun u ↦ u.1 - (n : ℤ) • u.2) - entropyPMF pX ≤ M n :=
      le_max_left _ _
    have hle2 : entropyRV (pX.prod pY) (fun u ↦ u.1 + (n : ℤ) • u.2) - entropyPMF pX ≤ M n :=
      le_max_right _ _
    unfold M
    rw [heq1, heq2]
    exact max_le (by linarith) (by linarith)
  have hM_step2 : ∀ n : ℕ, M (2 * n) ≤ M n + 6 * ruzsaDistPMF pX pY := by
    intro n
    have hplus := entropyPMF_sub_zsmul_step_two hpX hpY (n : ℤ)
    have hminus := entropyPMF_sub_zsmul_step_two hpX hpY (-(n : ℤ))
    have heq1 : (fun u : G × G ↦ u.1 - ((2 * n : ℕ) : ℤ) • u.2) =
        (fun u : G × G ↦ u.1 - (2 * (n : ℤ)) • u.2) := by
      funext u; push_cast; rfl
    have heq2 : (fun u : G × G ↦ u.1 + ((2 * n : ℕ) : ℤ) • u.2) =
        (fun u : G × G ↦ u.1 - (2 * (-(n : ℤ))) • u.2) := by
      funext u; push_cast; simp [sub_eq_add_neg]
    have heq3 : (fun u : G × G ↦ u.1 - (-(n : ℤ)) • u.2) =
        (fun u : G × G ↦ u.1 + (n : ℤ) • u.2) := by
      funext u; simp [sub_eq_add_neg]
    rw [heq3] at hminus
    have hle1 : entropyRV (pX.prod pY) (fun u ↦ u.1 - (n : ℤ) • u.2) - entropyPMF pX ≤ M n :=
      le_max_left _ _
    have hle2 : entropyRV (pX.prod pY) (fun u ↦ u.1 + (n : ℤ) • u.2) - entropyPMF pX ≤ M n :=
      le_max_right _ _
    unfold M
    rw [heq1, heq2]
    exact max_le (by linarith) (by linarith)
  have hM_log : ∀ n : ℕ, M n ≤ (4 + 10 * (Nat.log 2 n : ℝ)) * ruzsaDistPMF pX pY := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [hM0]; linarith
      rcases eq_or_ne n 1 with rfl | hn1
      · have h1 := hM_step1 0
        rw [hM0] at h1
        simp only [Nat.log_one_right, Nat.cast_zero, mul_zero, add_zero]
        linarith
      have hn2 : 2 ≤ n := by omega
      have hhalf_lt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := by
        rw [Nat.log_of_one_lt_of_le (by omega) hn2, add_comm]
      have hih := ih (n / 2) hhalf_lt
      have hmod : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
      rcases hmod with heven | hodd
      · have h2 := hM_step2 (n / 2)
        rw [← heven] at h2
        rw [hlog, Nat.cast_add, Nat.cast_one]
        nlinarith
      · have h1 := hM_step1 (2 * (n / 2))
        have h2 := hM_step2 (n / 2)
        rw [← hodd] at h1
        rw [hlog, Nat.cast_add, Nat.cast_one]
        nlinarith
  have hmap_eq : entropyRV P (fun ω ↦ X ω - a • Y ω) =
      entropyRV (pX.prod pY) (fun u ↦ u.1 - a • u.2) := by
    have h1 : (fun ω ↦ X ω - a • Y ω) =
        (fun u : G × G ↦ u.1 - a • u.2) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
    rw [entropyRV_def, entropyRV_def, h1, ← PMF.map_comp, hXY]
  have hX_eq : entropyRV P X = entropyPMF pX := entropyRV_def P X
  have hd_eq : ruzsaDistRV P X P Y = ruzsaDistPMF pX pY := ruzsaDistRV_def P X P Y
  rw [hmap_eq, hX_eq, hd_eq]
  rcases Int.natAbs_eq a with ha | ha
  · calc entropyRV (pX.prod pY) (fun u ↦ u.1 - a • u.2) - entropyPMF pX
        = entropyRV (pX.prod pY) (fun u ↦ u.1 - (a.natAbs : ℤ) • u.2) - entropyPMF pX := by
            congr 2; funext u; rw [← ha]
      _ ≤ M a.natAbs := le_max_left _ _
      _ ≤ (4 + 10 * (Nat.log 2 a.natAbs : ℝ)) * ruzsaDistPMF pX pY := hM_log a.natAbs
  · calc entropyRV (pX.prod pY) (fun u ↦ u.1 - a • u.2) - entropyPMF pX
        = entropyRV (pX.prod pY) (fun u ↦ u.1 + (a.natAbs : ℤ) • u.2) - entropyPMF pX := by
            congr 2; funext u; rw [ha]; simp [sub_eq_add_neg]
      _ ≤ M a.natAbs := le_max_right _ _
      _ ≤ (4 + 10 * (Nat.log 2 a.natAbs : ℝ)) * ruzsaDistPMF pX pY := hM_log a.natAbs

end LinearDilates

end Papers.arxiv_2404_02244

end
