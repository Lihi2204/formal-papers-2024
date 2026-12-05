module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thamer Hmidhi, Radhouane Fekih-Salem, and
   Jérôme Harmand, "Analysis of anaerobic digestion model with two serial interconnected
   chemostats", arXiv:2408.04984 (v1, HFH-24-08-09.tex), https://arxiv.org/abs/2408.04984v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2408_04984.Regions
public import Papers.arxiv_2408_04984.Surfaces

/-!
# Multistability Classification Across Colors and Operating-Diagram Regions

Proves genuine 4D (`State4`) and 8D (`State8`) monostability, bistability, and tristability
(`HasExactLESCount` `1`, `2`, `3`) for all color patterns (`HFH-24-08-09.tex`, lines 1240–1265) and
all 70 operating-diagram regions `regionBehaviorJ0`..`regionBehaviorJ69`,
coexistence single-LES upgrades (`E01_11_SingleLES`, `E11_11_SingleLES`), the `Fin 70` trichotomy
`multistability_trichotomy_of_regionBehaviorJi`, and unconditional 4D/8D tristability on tabulated
biological kinetics (`isTristable_opBlackTristable`, `isTristable_opMagentaTristable`).

## Formalization Notes

In `arXiv:2408.04984v1` (`HFH-24-08-09.tex`, lines 1254, 1256), `\mathcal{J}_{31}` and
`\mathcal{J}_{48}` are grouped under white and gold bistability following their un-repaired Table 6
rows (`Regions.lean`); on the repaired rows, `\mathcal{J}_{31}` is tan monostable and
`\mathcal{J}_{48}` is brown/coral tristable.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

/-! ## 1. Coexistence Single-LES Predicates and Upgrades -/

/-- Strengthened coexistence status for `\mathcal{E}_{01}^{11}`: a unique branch is `IsBranchLES`,
and every reduced equilibrium branch of `eqE01_11At` is `IsBranchLES` or `IsBranchUnstable`. -/
def E01_11_SingleLES (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E01_11_UniqueLES sc op μ₁ μ₂ m₁ s₂m ∧ ∀ x22 : ℝ,
    (IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) →
    IsBranchLES sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∨
      IsBranchUnstable sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22)

/-- Strengthened coexistence status for `\mathcal{E}_{11}^{11}`: a unique branch is `IsBranchLES`,
and every reduced equilibrium branch of `eqE11_11At` is `IsBranchLES` or `IsBranchUnstable`. -/
def E11_11_SingleLES (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E11_11_UniqueLES sc op μ₁ μ₂ m₁ s₂m ∧ ∀ x22 : ℝ,
    (IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) →
    IsBranchLES sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∨
      IsBranchUnstable sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22)

section SingleLESUpgrades

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
  (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₁ h₂

theorem e01_11_singleLES_of_stabilizable_x2m_le (hs : E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m)
    (hxm : x2m sc op s₂m ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) ≤
      (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) :
    E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m :=
  ⟨e01_11_uniqueLES_of_stabilizable_x2m_le h₁ h₂ hs hxm,
    fun _ hE ↦ Or.inl (isLES_E01_11At_of_x2m_le h₁ h₂ hE hs.2.1 hs.2.2.1 hxm)⟩

theorem e11_11_singleLES_of_stabilizable_x2m_le (hs : E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m)
    (hxm : x2m sc op s₂m (x12SolE10 sc op μ₁ m₁) ≤ x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0)) :
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m :=
  ⟨e11_11_uniqueLES_of_stabilizable_x2m_le h₁ h₂ hs hxm,
    fun _ hE ↦ Or.inl (isLES_E11_11At_of_x2m_le h₁ h₂ hE hs.2.1 hxm)⟩

theorem e01_11_singleLES_of_stabilizable_simple (hs : E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m)
    (hu : E01_11_UniqueLES sc op μ₁ μ₂ m₁ s₂m)
    (hsimple : ∀ x22 ∈ Ioo ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)
        ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃),
      f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 =
          g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) x22 →
        deriv (f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) x22 ≠
          deriv (g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)) x22) :
    E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m :=
  ⟨hu, fun x22 hE ↦ let ⟨_, _, hm, hfg⟩ := (isReducedEq_eqE01_11At_iff h₁ h₂).mp hE
    (lt_or_gt_of_ne (hsimple x22 hm hfg)).imp (hs.2.2.2 x22 hE).1 (hs.2.2.2 x22 hE).2⟩

theorem e11_11_singleLES_of_stabilizable_simple (hs : E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m)
    (hu : E11_11_UniqueLES sc op μ₁ μ₂ m₁ s₂m)
    (hsimple : ∀ x22 ∈ Ioo (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))
        ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃),
      f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) x22 =
          g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0)) x22 →
        deriv (f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁)) x22 ≠
          deriv (g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))) x22) :
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m := by
  refine ⟨hu, fun x22 hE ↦ ?_⟩
  obtain ⟨-, hm, hfg⟩ := (isReducedEq_eqE11_11At_iff h₁ h₂).mp hE
  exact (lt_or_gt_of_ne (hsimple x22 (by simpa [x21R_eqE11_11At] using hm)
    (by simpa [x21R_eqE11_11At] using hfg))).imp (hs.2.2 x22 hE).1 (hs.2.2 x22 hE).2

end SingleLESUpgrades

/-! ## 2. Positivity-Signature Engine for `HasExactLESCount` -/

/-- Non-LES status (`Absent ∨ Unstable`) for `\mathcal{E}_{00}^{01}`. -/
abbrev E00_01_Inactive (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  E00_01_Absent sc op μ₁ μ₂ s₂m ∨ E00_01_Unstable sc op μ₁ μ₂ s₂m
/-- Non-LES status (`Absent ∨ Unstable`) for `\mathcal{E}_{00}^{10}`. -/
abbrev E00_10_Inactive (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ : ℝ) : Prop :=
  E00_10_Absent sc op μ₁ μ₂ m₁ ∨ E00_10_Unstable sc op μ₁ μ₂ m₁
/-- Non-LES status (`Absent ∨ Unstable`) for `\mathcal{E}_{00}^{11}`. -/
abbrev E00_11_Inactive (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop := E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∨ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m
/-- Non-LES status (`Absent ∨ Unstable`) for `\mathcal{E}_{10}^{10}`. -/
abbrev E10_10_Inactive (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ : ℝ) : Prop :=
  E10_10_Absent sc op μ₁ μ₂ m₁ ∨ E10_10_Unstable sc op μ₁ μ₂ m₁
/-- Non-LES status (`Absent ∨ Unstable`) for `\mathcal{E}_{10}^{11}`. -/
abbrev E10_11_Inactive (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop := E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∨ E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m
/-- Non-LES status (`Absent ∨ Unstable`) for `\mathcal{E}_{01}^{01}`. -/
abbrev E01_01_Inactive (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (s₂m : ℝ) : Prop :=
  E01_01_Absent sc op μ₁ μ₂ s₂m ∨ E01_01_Unstable sc op μ₁ μ₂ s₂m
/-- Non-LES status (`Absent ∨ Unstable`) for `\mathcal{E}_{01}^{11}`. -/
abbrev E01_11_Inactive (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop := E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∨ E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m

private noncomputable def posSig4 (x : State4) : Bool × Bool × Bool × Bool :=
  (decide (0 < x11R x), decide (0 < x21R x), decide (0 < x12R x), decide (0 < x22R x))
private lemma decF {r : ℝ} [Decidable (0 < r)] (h : r = 0) : decide (0 < r) = false :=
  decide_eq_false (by rw [h]; exact lt_irrefl 0)
private lemma decT {r : ℝ} [Decidable (0 < r)] (h : 0 < r) : decide (0 < r) = true :=
  decide_eq_true h
private lemma mkSig {b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : Bool} (h₀ : b₀ = c₀) (h₁ : b₁ = c₁)
    (h₂ : b₂ = c₂) (h₃ : b₃ = c₃) : (b₀, b₁, b₂, b₃) = (c₀, c₁, c₂, c₃) := by
  subst h₀ h₁ h₂ h₃; rfl

private def sigOfSlot : Fin 9 → Bool × Bool × Bool × Bool
  | 0 => (false, false, false, false) | 1 => (false, false, false, true)
  | 2 => (false, false, true, false)  | 3 => (false, false, true, true)
  | 4 => (true, false, true, false)   | 5 => (true, false, true, true)
  | 6 => (false, true, false, true)   | 7 => (false, true, true, true)
  | 8 => (true, true, true, true)

private lemma sigOfSlot_injective : Function.Injective sigOfSlot := by decide

private def SlotProp (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    Fin 9 → Bool → Prop
  | 0, true => E00_00_LES sc op μ₁ μ₂            | 0, false => E00_00_Unstable sc op μ₁ μ₂
  | 1, true => E00_01_LES sc op μ₁ μ₂ s₂m        | 1, false => E00_01_Inactive sc op μ₁ μ₂ s₂m
  | 2, true => E00_10_LES sc op μ₁ μ₂ m₁         | 2, false => E00_10_Inactive sc op μ₁ μ₂ m₁
  | 3, true => E00_11_LES sc op μ₁ μ₂ m₁ s₂m     | 3, false => E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m
  | 4, true => E10_10_LES sc op μ₁ μ₂ m₁         | 4, false => E10_10_Inactive sc op μ₁ μ₂ m₁
  | 5, true => E10_11_LES sc op μ₁ μ₂ m₁ s₂m     | 5, false => E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m
  | 6, true => E01_01_LES sc op μ₁ μ₂ s₂m        | 6, false => E01_01_Inactive sc op μ₁ μ₂ s₂m
  | 7, true => E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m | 7, false => E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m
  | 8, true => E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m | 8, false => E11_11_Absent sc op μ₁ μ₂ m₁ s₂m

private noncomputable def chooseX22_01 {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} : (b : Bool) → SlotProp sc op μ₁ μ₂ m₁ s₂m 7 b → ℝ
  | true, h => Classical.choose h.1 | false, _ => 0
private noncomputable def chooseX22_11 {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} : (b : Bool) → SlotProp sc op μ₁ μ₂ m₁ s₂m 8 b → ℝ
  | true, h => Classical.choose h.1 | false, _ => 0

private lemma hasExactLESCount_of_slots {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool) (k : ℕ)
    (hk : ((List.finRange 9).filter fun j : Fin 9 ↦
      ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈] j).length = k)
    (s0 : SlotProp sc op μ₁ μ₂ m₁ s₂m 0 b₀) (s1 : SlotProp sc op μ₁ μ₂ m₁ s₂m 1 b₁)
    (s2 : SlotProp sc op μ₁ μ₂ m₁ s₂m 2 b₂) (s3 : SlotProp sc op μ₁ μ₂ m₁ s₂m 3 b₃)
    (s4 : SlotProp sc op μ₁ μ₂ m₁ s₂m 4 b₄) (s5 : SlotProp sc op μ₁ μ₂ m₁ s₂m 5 b₅)
    (s6 : SlotProp sc op μ₁ μ₂ m₁ s₂m 6 b₆) (s7 : SlotProp sc op μ₁ μ₂ m₁ s₂m 7 b₇)
    (s8 : SlotProp sc op μ₁ μ₂ m₁ s₂m 8 b₈) : HasExactLESCount sc op μ₁ μ₂ k := by
  classical
  let b : Fin 9 → Bool := ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈]
  let pt : Fin 9 → State4
    | 0 => eqE00_00 | 1 => eqE00_01 sc op μ₂ s₂m | 2 => eqE00_10 sc op μ₁ m₁
    | 3 => eqE00_11 sc op μ₁ μ₂ m₁ s₂m | 4 => eqE10_10 sc op μ₁ m₁
    | 5 => eqE10_11 sc op μ₁ μ₂ m₁ s₂m | 6 => eqE01_01 sc op μ₂ s₂m
    | 7 => eqE01_11At sc op μ₁ μ₂ m₁ s₂m (chooseX22_01 b₇ s7)
    | 8 => eqE11_11At sc op μ₁ μ₂ m₁ s₂m (chooseX22_11 b₈ s8)
  have hpt : ∀ j : Fin 9, b j = true →
      IsReducedEq sc op μ₁ μ₂ (pt j) ∧ IsBranchLES sc op μ₁ μ₂ (pt j) ∧
        posSig4 (pt j) = sigOfSlot j := by
    intro j hj; fin_cases j <;> dsimp only [b, pt, posSig4, sigOfSlot] at hj ⊢ <;> subst hj
    · exact ⟨s0.1, s0.2, mkSig (decF (by simp)) (decF (by simp)) (decF (by simp)) (decF (by simp))⟩
    · exact ⟨s1.1, s1.2.2, mkSig (decF (by simp)) (decF (by simp)) (decF (by simp)) (decT s1.2.1)⟩
    · exact ⟨s2.1, s2.2.2, mkSig (decF (by simp)) (decF (by simp)) (decT s2.2.1) (decF (by simp))⟩
    · exact ⟨s3.1, s3.2.2.2, mkSig (decF (by simp)) (decF (by simp)) (decT s3.2.1) (decT s3.2.2.1)⟩
    · exact ⟨s4.1, s4.2.2.2, mkSig (decT s4.2.1) (decF (by simp)) (decT s4.2.2.1) (decF (by simp))⟩
    · exact ⟨s5.1, s5.2.2.2.2, mkSig (decT s5.2.1) (decF (by simp)) (decT s5.2.2.1)
        (decT s5.2.2.2.1)⟩
    · exact ⟨s6.1, s6.2.2.2, mkSig (decF (by simp)) (decT s6.2.1) (decF (by simp)) (decT s6.2.2.1)⟩
    · have hc := (Classical.choose_spec s7.1).1
      exact ⟨hc.1, hc.2.2.2.2, mkSig (decF (by simp)) (decT hc.2.1) (decT hc.2.2.1)
        (decT (by simpa [chooseX22_01] using hc.2.2.2.1))⟩
    · have hc := (Classical.choose_spec s8.1).1
      exact ⟨hc.1, hc.2.2.2.2.2, mkSig (decT hc.2.1) (decT hc.2.2.1) (decT hc.2.2.2.1)
        (decT (by simpa [chooseX22_11] using hc.2.2.2.2.1))⟩
  let L : List (Fin 9) := (List.finRange 9).filter b
  let S : Finset State4 := (L.map pt).toFinset
  have hnd : (L.map pt).Nodup := ((List.nodup_finRange 9).filter b).map_on fun i hi j hj hij ↦
    sigOfSlot_injective <| (hpt i (List.mem_filter.mp hi).2).2.2.symm.trans
      ((congrArg posSig4 hij).trans (hpt j (List.mem_filter.mp hj).2).2.2)
  rw [← (List.toFinset_card_of_nodup hnd).trans ((List.length_map pt).trans hk)]
  refine hasExactLESCount_of_finset S (fun x hx ↦ ?_) (fun x hx hn ↦ ?_)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact ⟨(hpt j (List.mem_filter.mp hj).2).1, (hpt j (List.mem_filter.mp hj).2).2.1⟩
  · have hnot (j : Fin 9) (hj : b j = true) : x ≠ pt j := fun heq ↦ hn <| heq ▸
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩))
    rcases (isReducedEq_classification h₁ h₂ x).mp hx with
      rfl | ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩ | ⟨hmax, rfl⟩ | ⟨hmax, rfl⟩ |
      ⟨hlt, rfl⟩ | ⟨hlt, hp1, rfl⟩ | ⟨hlt, hp2, rfl⟩ | ⟨hlt, rfl⟩ | ⟨hlt, hm, hfg, heq⟩ |
      ⟨hl12, hl21, hm, hfg, heq⟩ | ⟨hl12, hl22, hm, hfg, heq⟩ | ⟨hmax, hm, hfg, heq⟩ |
      ⟨hmax, hm, hfg, heq⟩
    · cases b₀ with | false => exact s0.2 | true => exact absurd rfl (hnot 0 rfl)
    · cases b₁ with
      | false => exact s1.elim (absurd ((isReducedEq_eqE00_01_iff h₁ h₂).mpr hlt)) (·.2.2)
      | true => exact absurd rfl (hnot 1 rfl)
    · exact (unstable_E00_02 h₁ h₂ hlt).2.2
    · cases b₂ with
      | false => exact s2.elim (absurd ((isReducedEq_eqE00_10_iff h₁ h₂).mpr hlt)) (·.2.2)
      | true => exact absurd rfl (hnot 2 rfl)
    · cases b₃ with
      | false => exact s3.elim (absurd ((isReducedEq_eqE00_11_iff h₁ h₂).mpr hmax)) (·.2.2.2)
      | true => exact absurd rfl (hnot 3 rfl)
    · exact (unstable_E00_12 h₁ h₂ hmax).2.2
    · cases b₄ with
      | false => exact s4.elim (absurd ((isReducedEq_eqE10_10_iff h₁ h₂).mpr hlt)) (·.2.2.2)
      | true => exact absurd rfl (hnot 4 rfl)
    · cases b₅ with
      | false =>
        exact s5.elim (absurd ((isReducedEq_eqE10_11_iff h₁ h₂).mpr ⟨hlt, hp1⟩)) (·.2.2.2.2)
      | true => exact absurd rfl (hnot 5 rfl)
    · exact (unstable_E10_12 h₁ h₂ hlt hp2).2.2
    · cases b₆ with
      | false => exact s6.elim (absurd ((isReducedEq_eqE01_01_iff h₁ h₂).mpr hlt)) (·.2.2.2)
      | true => exact absurd rfl (hnot 6 rfl)
    · exact heq ▸
        (unstable_E02_01 h₁ h₂ ((isReducedEq_eqE02_01At_iff h₁ h₂).mpr ⟨hlt, hm, hfg⟩)).2.2
    · have hbr := (isReducedEq_eqE01_11At_iff h₁ h₂).mpr ⟨hl12, hl21, hm, hfg⟩
      cases b₇ with
      | false => exact heq ▸ s7.elim (fun a ↦ (a ⟨x22R x, hbr⟩).elim) fun hu ↦ hu.2 (x22R x) hbr
      | true =>
        refine (s7.2 (x22R x) hbr).elim (fun hles ↦ ?_) (heq ▸ ·)
        have u := (Classical.choose_spec s7.1).2 (x22R x)
          ⟨hbr.1, hbr.2.1, hbr.2.2.1, hbr.2.2.2, hles⟩
        exact (hnot 7 rfl (by dsimp only [pt, chooseX22_01]; rw [← u]; exact heq)).elim
    · exact heq ▸
        (unstable_E02_11 h₁ h₂ ((isReducedEq_eqE02_11At_iff h₁ h₂).mpr ⟨hl12, hl22, hm, hfg⟩)).2.2
    · have hbr := (isReducedEq_eqE11_11At_iff h₁ h₂).mpr ⟨hmax, hm, hfg⟩
      cases b₈ with
      | false => exact (s8 ⟨x22R x, hbr⟩).elim
      | true =>
        refine (s8.2 (x22R x) hbr).elim (fun hles ↦ ?_) (heq ▸ ·)
        have u := (Classical.choose_spec s8.1).2 (x22R x)
          ⟨hbr.1, hbr.2.1, hbr.2.2.1, hbr.2.2.2.1, hbr.2.2.2.2, hles⟩
        exact (hnot 8 rfl (by dsimp only [pt, chooseX22_11]; rw [← u]; exact heq)).elim
    · exact heq ▸
        (unstable_E12_11 h₁ h₂ ((isReducedEq_eqE12_11At_iff h₁ h₂).mpr ⟨hmax, hm, hfg⟩)).2.2

/-! ## 3. Color Multistability Classification (`HFH-24-08-09.tex`, lines 1240–1265) -/

private class AsSlot (C S : Prop) : Prop where toSlot : C → S
private instance {A B : Prop} : AsSlot A (A ∨ B) := ⟨Or.inl⟩
private instance {A B : Prop} : AsSlot B (A ∨ B) := ⟨Or.inr⟩
private instance {A : Prop} : AsSlot A A := ⟨id⟩

private lemma c11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop}
    (h : p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14) : p11 :=
  h.2.2.2.2.2.2.2.2.2.2.2.1
private lemma c13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop}
    (h : p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14) : p13 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma regN {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 S0 S1 S2 S3 S4 S5 S6 S7 S8
    R : Prop} (h : p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14)
    (col : S0 → S1 → S2 → S3 → S4 → S5 → S6 → S7 → S8 → R) [AsSlot p0 S0] [AsSlot p1 S1]
    [AsSlot p3 S2] [AsSlot p4 S3] [AsSlot p6 S4] [AsSlot p7 S5] [AsSlot p9 S6] [AsSlot p11 S7]
    [AsSlot p13 S8] : R :=
  let ⟨c0, c1, _, c3, c4, _, c6, c7, _, c9, _, c11, _, c13, _⟩ := h
  col (AsSlot.toSlot c0) (AsSlot.toSlot c1) (AsSlot.toSlot c3) (AsSlot.toSlot c4) (AsSlot.toSlot c6)
    (AsSlot.toSlot c7) (AsSlot.toSlot c9) (AsSlot.toSlot c11) (AsSlot.toSlot c13)

private lemma reg0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 S0 S1 S2 S3 S4 S5 S6 S7 S8
    R : Prop} (h : p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14)
    (col : S0 → S1 → S2 → S3 → S4 → S5 → S6 → S7 → S8 → R) [AsSlot p0 S0] [AsSlot p1 S1]
    [AsSlot p3 S2] [AsSlot p4 S3] [AsSlot p6 S4] [AsSlot p7 S5] [AsSlot p9 S6] [AsSlot p13 S8] :
    S7 → R := fun hs ↦ let ⟨c0, c1, _, c3, c4, _, c6, c7, _, c9, _, _, _, c13, _⟩ := h
  col (AsSlot.toSlot c0) (AsSlot.toSlot c1) (AsSlot.toSlot c3) (AsSlot.toSlot c4) (AsSlot.toSlot c6)
    (AsSlot.toSlot c7) (AsSlot.toSlot c9) hs (AsSlot.toSlot c13)

private lemma reg1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 S0 S1 S2 S3 S4 S5 S6 S7 S8
    R : Prop} (h : p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14)
    (col : S0 → S1 → S2 → S3 → S4 → S5 → S6 → S7 → S8 → R) [AsSlot p0 S0] [AsSlot p1 S1]
    [AsSlot p3 S2] [AsSlot p4 S3] [AsSlot p6 S4] [AsSlot p7 S5] [AsSlot p9 S6] [AsSlot p11 S7] :
    S8 → R := fun hs ↦ let ⟨c0, c1, _, c3, c4, _, c6, c7, _, c9, _, c11, _, _, _⟩ := h
  col (AsSlot.toSlot c0) (AsSlot.toSlot c1) (AsSlot.toSlot c3) (AsSlot.toSlot c4) (AsSlot.toSlot c6)
    (AsSlot.toSlot c7) (AsSlot.toSlot c9) (AsSlot.toSlot c11) hs

private lemma sl {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
    (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) (m k : ℕ)
    (hk : ((List.finRange 9).filter fun j : Fin 9 ↦ m.testBit j.1).length = k := by decide) :
    SlotProp sc op μ₁ μ₂ m₁ s₂m 0 (m.testBit 0) → SlotProp sc op μ₁ μ₂ m₁ s₂m 1 (m.testBit 1) →
    SlotProp sc op μ₁ μ₂ m₁ s₂m 2 (m.testBit 2) → SlotProp sc op μ₁ μ₂ m₁ s₂m 3 (m.testBit 3) →
    SlotProp sc op μ₁ μ₂ m₁ s₂m 4 (m.testBit 4) → SlotProp sc op μ₁ μ₂ m₁ s₂m 5 (m.testBit 5) →
    SlotProp sc op μ₁ μ₂ m₁ s₂m 6 (m.testBit 6) → SlotProp sc op μ₁ μ₂ m₁ s₂m 7 (m.testBit 7) →
    SlotProp sc op μ₁ μ₂ m₁ s₂m 8 (m.testBit 8) → HasExactLESCount sc op μ₁ μ₂ k :=
  @hasExactLESCount_of_slots sc op μ₁ μ₂ m₁ s₂m h₁ h₂ (m.testBit 0) (m.testBit 1) (m.testBit 2)
    (m.testBit 3) (m.testBit 4) (m.testBit 5) (m.testBit 6) (m.testBit 7) (m.testBit 8) k
    (by rw [← hk]; congr 2; funext j; fin_cases j <;> rfl)

section ColorAndRegionClassification

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
  (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₁ h₂

theorem isMonostable_cyan : E00_00_LES sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ := sl h₁ h₂ 1 1
theorem isMonostable_grey : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_LES sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ := sl h₁ h₂ 4 1
theorem isMonostable_yellow : E00_00_Unstable sc op μ₁ μ₂ → E00_01_LES sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ := sl h₁ h₂ 2 1
theorem isMonostable_blue : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_LES sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ := sl h₁ h₂ 8 1
theorem isMonostable_tan : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_LES sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ := sl h₁ h₂ 32 1
theorem isMonostable_sienna : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_LES sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ := sl h₁ h₂ 64 1
theorem isMonostable_green : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ := sl h₁ h₂ 128 1
theorem isMonostable_red : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ := sl h₁ h₂ 256 1
theorem isMonostable_violet : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_LES sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ := sl h₁ h₂ 16 1
theorem isBistable_pink : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_LES sc op μ₁ μ₂ m₁ → E00_11_LES sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ := sl h₁ h₂ 12 2
theorem isBistable_plum : E00_00_LES sc op μ₁ μ₂ → E00_01_LES sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ := sl h₁ h₂ 3 2
theorem isBistable_white : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_LES sc op μ₁ μ₂ m₁ → E10_11_LES sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ := sl h₁ h₂ 48 2
theorem isBistable_wheat : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_LES sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ := sl h₁ h₂ 288 2
theorem isBistable_gold : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_LES sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ := sl h₁ h₂ 136 2
theorem isBistable_turquoise : E00_00_Unstable sc op μ₁ μ₂ → E00_01_LES sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_LES sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ := sl h₁ h₂ 66 2
theorem isBistable_navy : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_LES sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ := sl h₁ h₂ 272 2
theorem isBistable_khaki : E00_00_LES sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_LES sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ := sl h₁ h₂ 65 2
theorem isTristable_magenta : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_LES sc op μ₁ μ₂ m₁ → E10_11_LES sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ := sl h₁ h₂ 304 3
theorem isTristable_brown : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_LES sc op μ₁ μ₂ m₁ → E00_11_LES sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ := sl h₁ h₂ 140 3
theorem isTristable_coral : E00_00_Unstable sc op μ₁ μ₂ → E00_01_Inactive sc op μ₁ μ₂ s₂m →
    E00_10_LES sc op μ₁ μ₂ m₁ → E00_11_LES sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_Inactive sc op μ₁ μ₂ s₂m → E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ := isTristable_brown h₁ h₂
theorem isTristable_black : E00_00_LES sc op μ₁ μ₂ → E00_01_LES sc op μ₁ μ₂ s₂m →
    E00_10_Inactive sc op μ₁ μ₂ m₁ → E00_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E10_10_Inactive sc op μ₁ μ₂ m₁ → E10_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E01_01_LES sc op μ₁ μ₂ s₂m → E01_11_Inactive sc op μ₁ μ₂ m₁ s₂m →
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ := sl h₁ h₂ 67 3

/-! ## 4. Multistability for All 70 Regions `regionBehaviorJ0`..`regionBehaviorJ69` -/

theorem isMonostable_of_regionBehaviorJ0 : regionBehaviorJ0 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_cyan h₁ h₂)
theorem isMonostable_of_regionBehaviorJ1 : regionBehaviorJ1 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_grey h₁ h₂)
theorem isBistable_of_regionBehaviorJ2 : regionBehaviorJ2 sc op μ₁ μ₂ m₁ s₂m →
    IsBistable sc op μ₁ μ₂ := fun h ↦ regN h (isBistable_pink h₁ h₂)
theorem isBistable_of_regionBehaviorJ3 : regionBehaviorJ3 sc op μ₁ μ₂ m₁ s₂m →
    IsBistable sc op μ₁ μ₂ := fun h ↦ regN h (isBistable_plum h₁ h₂)
theorem isMonostable_of_regionBehaviorJ4 : regionBehaviorJ4 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_yellow h₁ h₂)
theorem isMonostable_of_regionBehaviorJ5 : regionBehaviorJ5 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_blue h₁ h₂)
theorem isMonostable_of_regionBehaviorJ6 : regionBehaviorJ6 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_tan h₁ h₂)
theorem isBistable_of_regionBehaviorJ7 : regionBehaviorJ7 sc op μ₁ μ₂ m₁ s₂m →
    IsBistable sc op μ₁ μ₂ := fun h ↦ regN h (isBistable_white h₁ h₂)
theorem isBistable_of_regionBehaviorJ8 : regionBehaviorJ8 sc op μ₁ μ₂ m₁ s₂m →
    IsBistable sc op μ₁ μ₂ := fun h ↦ regN h (isBistable_pink h₁ h₂)
theorem isBistable_of_regionBehaviorJ9 : regionBehaviorJ9 sc op μ₁ μ₂ m₁ s₂m →
    IsBistable sc op μ₁ μ₂ := fun h ↦ regN h (isBistable_white h₁ h₂)
theorem isTristable_of_regionBehaviorJ10 : regionBehaviorJ10 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isTristable_of_regionBehaviorJ11 : regionBehaviorJ11 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isBistable_of_regionBehaviorJ12 : regionBehaviorJ12 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isBistable_wheat h₁ h₂)
theorem isBistable_of_regionBehaviorJ13 : regionBehaviorJ13 sc op μ₁ μ₂ m₁ s₂m →
    E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ :=
  fun h ↦ reg0 h (isBistable_gold h₁ h₂)
theorem isBistable_of_regionBehaviorJ14 : regionBehaviorJ14 sc op μ₁ μ₂ m₁ s₂m →
    IsBistable sc op μ₁ μ₂ := fun h ↦ regN h (isBistable_turquoise h₁ h₂)
theorem isMonostable_of_regionBehaviorJ15 : regionBehaviorJ15 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_sienna h₁ h₂)
theorem isMonostable_of_regionBehaviorJ16 : regionBehaviorJ16 sc op μ₁ μ₂ m₁ s₂m →
    E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg0 h (isMonostable_green h₁ h₂)
theorem isMonostable_of_regionBehaviorJ17 : regionBehaviorJ17 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isMonostable_red h₁ h₂)
theorem isBistable_of_regionBehaviorJ18 : regionBehaviorJ18 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isBistable_wheat h₁ h₂)
theorem isTristable_of_regionBehaviorJ19 : regionBehaviorJ19 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isTristable_of_regionBehaviorJ20 : regionBehaviorJ20 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isMonostable_of_regionBehaviorJ21 : regionBehaviorJ21 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isMonostable_red h₁ h₂)
theorem isMonostable_of_regionBehaviorJ22 : regionBehaviorJ22 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isMonostable_red h₁ h₂)
theorem isMonostable_of_regionBehaviorJ23 : regionBehaviorJ23 sc op μ₁ μ₂ m₁ s₂m →
    E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg0 h (isMonostable_green h₁ h₂)
theorem isTristable_of_regionBehaviorJ24 : regionBehaviorJ24 sc op μ₁ μ₂ m₁ s₂m →
    E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg0 h (isTristable_brown h₁ h₂)
theorem isMonostable_of_regionBehaviorJ25 : regionBehaviorJ25 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_blue h₁ h₂)
theorem isBistable_of_regionBehaviorJ26 : regionBehaviorJ26 sc op μ₁ μ₂ m₁ s₂m →
    IsBistable sc op μ₁ μ₂ := fun h ↦ regN h (isBistable_pink h₁ h₂)
theorem isTristable_of_regionBehaviorJ27 : regionBehaviorJ27 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isTristable_of_regionBehaviorJ28 : regionBehaviorJ28 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isBistable_of_regionBehaviorJ29 : regionBehaviorJ29 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isBistable_wheat h₁ h₂)
theorem isMonostable_of_regionBehaviorJ30 : regionBehaviorJ30 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isMonostable_red h₁ h₂)
theorem isMonostable_of_regionBehaviorJ31 : regionBehaviorJ31 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_tan h₁ h₂)
theorem isMonostable_of_regionBehaviorJ32 : regionBehaviorJ32 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_violet h₁ h₂)
theorem isBistable_of_regionBehaviorJ33 : regionBehaviorJ33 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isBistable_navy h₁ h₂)
theorem isBistable_of_regionBehaviorJ34 : regionBehaviorJ34 sc op μ₁ μ₂ m₁ s₂m →
    IsBistable sc op μ₁ μ₂ := fun h ↦ regN h (isBistable_khaki h₁ h₂)
theorem isMonostable_of_regionBehaviorJ35 : regionBehaviorJ35 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_sienna h₁ h₂)
theorem isMonostable_of_regionBehaviorJ36 : regionBehaviorJ36 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isMonostable_red h₁ h₂)
theorem isMonostable_of_regionBehaviorJ37 : regionBehaviorJ37 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isMonostable_red h₁ h₂)
theorem isBistable_of_regionBehaviorJ38 : regionBehaviorJ38 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isBistable_navy h₁ h₂)
theorem isBistable_of_regionBehaviorJ39 : regionBehaviorJ39 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isBistable_navy h₁ h₂)
theorem isTristable_of_regionBehaviorJ40 : regionBehaviorJ40 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isMonostable_of_regionBehaviorJ41 : regionBehaviorJ41 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isMonostable_red h₁ h₂)
theorem isMonostable_of_regionBehaviorJ42 : regionBehaviorJ42 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isMonostable_red h₁ h₂)
theorem isMonostable_of_regionBehaviorJ43 : regionBehaviorJ43 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_sienna h₁ h₂)
theorem isMonostable_of_regionBehaviorJ44 : regionBehaviorJ44 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isMonostable_red h₁ h₂)
theorem isMonostable_of_regionBehaviorJ45 : regionBehaviorJ45 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isMonostable_red h₁ h₂)
theorem isMonostable_of_regionBehaviorJ46 : regionBehaviorJ46 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isMonostable_red h₁ h₂)
theorem isTristable_of_regionBehaviorJ47 : regionBehaviorJ47 sc op μ₁ μ₂ m₁ s₂m →
    IsTristable sc op μ₁ μ₂ := fun h ↦ regN h (isTristable_black h₁ h₂)
theorem isTristable_of_regionBehaviorJ48 : regionBehaviorJ48 sc op μ₁ μ₂ m₁ s₂m →
    E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg0 h (isTristable_brown h₁ h₂)
theorem isTristable_of_regionBehaviorJ49 : regionBehaviorJ49 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isTristable_of_regionBehaviorJ50 : regionBehaviorJ50 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isTristable_of_regionBehaviorJ51 : regionBehaviorJ51 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isBistable_of_regionBehaviorJ52 : regionBehaviorJ52 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isBistable_wheat h₁ h₂)
theorem isTristable_of_regionBehaviorJ53 : regionBehaviorJ53 sc op μ₁ μ₂ m₁ s₂m →
    E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg0 h (isTristable_brown h₁ h₂)
theorem isBistable_of_regionBehaviorJ54 : regionBehaviorJ54 sc op μ₁ μ₂ m₁ s₂m →
    E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ :=
  fun h ↦ reg0 h (isBistable_gold h₁ h₂)
theorem isBistable_of_regionBehaviorJ55 : regionBehaviorJ55 sc op μ₁ μ₂ m₁ s₂m →
    IsBistable sc op μ₁ μ₂ := fun h ↦ regN h (isBistable_turquoise h₁ h₂)
theorem isMonostable_of_regionBehaviorJ56 : regionBehaviorJ56 sc op μ₁ μ₂ m₁ s₂m →
    E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg0 h (isMonostable_green h₁ h₂)
theorem isBistable_of_regionBehaviorJ57 : regionBehaviorJ57 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isBistable_wheat h₁ h₂)
theorem isTristable_of_regionBehaviorJ58 : regionBehaviorJ58 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isTristable_of_regionBehaviorJ59 : regionBehaviorJ59 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isTristable_of_regionBehaviorJ60 : regionBehaviorJ60 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isBistable_of_regionBehaviorJ61 : regionBehaviorJ61 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isBistable_wheat h₁ h₂)
theorem isMonostable_of_regionBehaviorJ62 : regionBehaviorJ62 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isMonostable_red h₁ h₂)
theorem isMonostable_of_regionBehaviorJ63 : regionBehaviorJ63 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_tan h₁ h₂)
theorem isMonostable_of_regionBehaviorJ64 : regionBehaviorJ64 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_blue h₁ h₂)
theorem isMonostable_of_regionBehaviorJ65 : regionBehaviorJ65 sc op μ₁ μ₂ m₁ s₂m →
    IsMonostable sc op μ₁ μ₂ := fun h ↦ regN h (isMonostable_tan h₁ h₂)
theorem isMonostable_of_regionBehaviorJ66 : regionBehaviorJ66 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsMonostable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isMonostable_red h₁ h₂)
theorem isBistable_of_regionBehaviorJ67 : regionBehaviorJ67 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsBistable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isBistable_wheat h₁ h₂)
theorem isTristable_of_regionBehaviorJ68 : regionBehaviorJ68 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)
theorem isTristable_of_regionBehaviorJ69 : regionBehaviorJ69 sc op μ₁ μ₂ m₁ s₂m →
    E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m → IsTristable sc op μ₁ μ₂ :=
  fun h ↦ reg1 h (isTristable_magenta h₁ h₂)

/-- Unified multistability trichotomy across all 70 operating-diagram regions: every
`regionBehaviorJi` (`i : Fin 70`) is `IsMonostable`, `IsBistable`, or `IsTristable`. -/
theorem multistability_trichotomy_of_regionBehaviorJi {i : Fin 70}
    (hi : regionBehaviorJi sc op μ₁ μ₂ m₁ s₂m i)
    (h01 : E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m → E01_11_SingleLES sc op μ₁ μ₂ m₁ s₂m)
    (h11 : E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m → E11_11_SingleLES sc op μ₁ μ₂ m₁ s₂m) :
    IsMonostable sc op μ₁ μ₂ ∨ IsBistable sc op μ₁ μ₂ ∨ IsTristable sc op μ₁ μ₂ := by
  let m (x : IsMonostable sc op μ₁ μ₂) :
      IsMonostable sc op μ₁ μ₂ ∨ IsBistable sc op μ₁ μ₂ ∨ IsTristable sc op μ₁ μ₂ := Or.inl x
  let b (x : IsBistable sc op μ₁ μ₂) :
      IsMonostable sc op μ₁ μ₂ ∨ IsBistable sc op μ₁ μ₂ ∨ IsTristable sc op μ₁ μ₂ :=
    Or.inr (Or.inl x)
  let t (x : IsTristable sc op μ₁ μ₂) :
      IsMonostable sc op μ₁ μ₂ ∨ IsBistable sc op μ₁ μ₂ ∨ IsTristable sc op μ₁ μ₂ :=
    Or.inr (Or.inr x)
  rcases i with ⟨v, hv⟩; interval_cases v <;> [
    exact m (regN hi (isMonostable_cyan h₁ h₂)); exact m (regN hi (isMonostable_grey h₁ h₂));
    exact b (regN hi (isBistable_pink h₁ h₂)); exact b (regN hi (isBistable_plum h₁ h₂));
    exact m (regN hi (isMonostable_yellow h₁ h₂)); exact m (regN hi (isMonostable_blue h₁ h₂));
    exact m (regN hi (isMonostable_tan h₁ h₂)); exact b (regN hi (isBistable_white h₁ h₂));
    exact b (regN hi (isBistable_pink h₁ h₂)); exact b (regN hi (isBistable_white h₁ h₂));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact b (reg1 hi (isBistable_wheat h₁ h₂) (h11 (c13 hi)));
    exact b (reg0 hi (isBistable_gold h₁ h₂) (h01 (c11 hi)));
    exact b (regN hi (isBistable_turquoise h₁ h₂)); exact m (regN hi (isMonostable_sienna h₁ h₂));
    exact m (reg0 hi (isMonostable_green h₁ h₂) (h01 (c11 hi)));
    exact m (reg1 hi (isMonostable_red h₁ h₂) (h11 (c13 hi)));
    exact b (reg1 hi (isBistable_wheat h₁ h₂) (h11 (c13 hi)));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact m (reg1 hi (isMonostable_red h₁ h₂) (h11 (c13 hi)));
    exact m (reg1 hi (isMonostable_red h₁ h₂) (h11 (c13 hi)));
    exact m (reg0 hi (isMonostable_green h₁ h₂) (h01 (c11 hi)));
    exact t (reg0 hi (isTristable_brown h₁ h₂) (h01 (c11 hi)));
    exact m (regN hi (isMonostable_blue h₁ h₂)); exact b (regN hi (isBistable_pink h₁ h₂));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact b (reg1 hi (isBistable_wheat h₁ h₂) (h11 (c13 hi)));
    exact m (reg1 hi (isMonostable_red h₁ h₂) (h11 (c13 hi)));
    exact m (regN hi (isMonostable_tan h₁ h₂)); exact m (regN hi (isMonostable_violet h₁ h₂));
    exact b (reg1 hi (isBistable_navy h₁ h₂) (h11 (c13 hi)));
    exact b (regN hi (isBistable_khaki h₁ h₂)); exact m (regN hi (isMonostable_sienna h₁ h₂));
    exact m (reg1 hi (isMonostable_red h₁ h₂) (h11 (c13 hi)));
    exact m (reg1 hi (isMonostable_red h₁ h₂) (h11 (c13 hi)));
    exact b (reg1 hi (isBistable_navy h₁ h₂) (h11 (c13 hi)));
    exact b (reg1 hi (isBistable_navy h₁ h₂) (h11 (c13 hi)));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact m (reg1 hi (isMonostable_red h₁ h₂) (h11 (c13 hi)));
    exact m (reg1 hi (isMonostable_red h₁ h₂) (h11 (c13 hi)));
    exact m (regN hi (isMonostable_sienna h₁ h₂));
    exact m (reg1 hi (isMonostable_red h₁ h₂) (h11 (c13 hi)));
    exact m (reg1 hi (isMonostable_red h₁ h₂) (h11 (c13 hi)));
    exact m (reg1 hi (isMonostable_red h₁ h₂) (h11 (c13 hi)));
    exact t (regN hi (isTristable_black h₁ h₂));
    exact t (reg0 hi (isTristable_brown h₁ h₂) (h01 (c11 hi)));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact b (reg1 hi (isBistable_wheat h₁ h₂) (h11 (c13 hi)));
    exact t (reg0 hi (isTristable_brown h₁ h₂) (h01 (c11 hi)));
    exact b (reg0 hi (isBistable_gold h₁ h₂) (h01 (c11 hi)));
    exact b (regN hi (isBistable_turquoise h₁ h₂));
    exact m (reg0 hi (isMonostable_green h₁ h₂) (h01 (c11 hi)));
    exact b (reg1 hi (isBistable_wheat h₁ h₂) (h11 (c13 hi)));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact b (reg1 hi (isBistable_wheat h₁ h₂) (h11 (c13 hi)));
    exact m (reg1 hi (isMonostable_red h₁ h₂) (h11 (c13 hi)));
    exact m (regN hi (isMonostable_tan h₁ h₂)); exact m (regN hi (isMonostable_blue h₁ h₂));
    exact m (regN hi (isMonostable_tan h₁ h₂));
    exact m (reg1 hi (isMonostable_red h₁ h₂) (h11 (c13 hi)));
    exact b (reg1 hi (isBistable_wheat h₁ h₂) (h11 (c13 hi)));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)));
    exact t (reg1 hi (isTristable_magenta h₁ h₂) (h11 (c13 hi)))]

end ColorAndRegionClassification

/-! ## 5. Unconditional 4D and 8D Tristability on Tabulated Biological Kinetics -/

private lemma tabStoich_k₁ : tabStoich.k₁ = 4214 / 100 := rfl
private lemma tabStoich_k₂ : tabStoich.k₂ = 1165 / 10 := rfl
private lemma tabStoich_k₃ : tabStoich.k₃ = 268 := rfl

private lemma tabHaldanePeak_bounds : 48 < tabHaldanePeak ∧ tabHaldanePeak < 49 := by
  have hp_pos : 0 < tabHaldanePeak := haldanePeak_pos (by norm_num) (by norm_num)
  have hp_sq : tabHaldanePeak ^ 2 = (928 / 100 : ℝ) * 256 :=
    haldanePeak_sq (by norm_num) (by norm_num)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma gt_tabHaldane_peak_of_535 {y : ℝ} (hy : y ≤ 535 / 1000) :
    y < tabHaldane tabHaldanePeak :=
  (hy.trans_lt (by rw [tabHaldane_def, haldaneGrowth_def]; norm_num : (535 / 1000 : ℝ) <
    tabHaldane 49)).trans_le (tabHaldane_isInhibited.le_peak (by norm_num))

private lemma lambda22_lt_of_gt_peak {s Di : ℝ} (hμ : tabHaldane s < Di)
    (hs : 49 ≤ s := by norm_num) (hDi0 : 0 < Di := by norm_num)
    (hDip : Di ≤ 535 / 1000 := by norm_num) : lambda22 tabHaldane tabHaldanePeak Di < ↑s :=
  ((apply_lt_iff_not_mem_lambda2 tabHaldane_isInhibited (by positivity) hDi0).mp hμ).resolve_left
    (not_lt_of_gt ((lambda21_lt_s2m tabHaldane_isInhibited hDi0 (gt_tabHaldane_peak_of_535
      hDip)).trans (WithTop.coe_lt_coe.mpr (tabHaldanePeak_bounds.2.trans_le hs))))

/-- Operating point `D = 0.17, r = 1/3, S₁^{in} = 0.1, S₂^{in} = 1000` in black region
`\mathcal{J}_{47}` (`\mathcal{E}_{00}^{00}`, `\mathcal{E}_{00}^{01}`, `\mathcal{E}_{01}^{01}`). -/
noncomputable def opBlackTristable : SerialOpParams :=
  ⟨17 / 100, 1 / 3, 1 / 10, 1000, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Unconditional 4D and 8D black tristability (`regionBehaviorJ47` ∧ `IsTristable`). -/
theorem isTristable_opBlackTristable :
    regionBehaviorJ47 tabStoich opBlackTristable tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      IsTristable tabStoich opBlackTristable tabMonod06 tabHaldane := by
  let p := opBlackTristable; have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have hD₁ : p.D₁ = 51 / 100 := by
    simp [p, opBlackTristable, SerialOpParams.D₁_def, SerialOpParams.r₁_def]; norm_num
  have hD₂ : p.D₂ = 51 / 200 := by
    simp [p, opBlackTristable, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have hs1_1 : ↑p.s1In < lambda1One p tabMonod06 (6 / 10) := by
    rw [lambda1One_def, lt_lambda1_iff_apply_lt h₁ p.s1In_nonneg p.D₁_pos, hD₁, tabMonod06_def,
      monodGrowth_def]; norm_num [p, opBlackTristable]
  have hs1_2 : ↑p.s1In < lambda1Two p tabMonod06 (6 / 10) := by
    rw [lambda1Two_def, lt_lambda1_iff_apply_lt h₁ p.s1In_nonneg p.D₂_pos, hD₂, tabMonod06_def,
      monodGrowth_def]; norm_num [p, opBlackTristable]
  have hs1_min := lt_min hs1_1 hs1_2
  have hl22_1 : lambda22One p tabHaldane tabHaldanePeak < ↑p.s2In := by
    rw [lambda22One_def, hD₁]; exact lambda22_lt_of_gt_peak
      (by rw [tabHaldane_def, haldaneGrowth_def]; norm_num [p, opBlackTristable])
      (by norm_num [p, opBlackTristable])
  have hl22_2 : lambda22Two p tabHaldane tabHaldanePeak < ↑p.s2In := by
    rw [lambda22Two_def, hD₂]; exact lambda22_lt_of_gt_peak
      (by rw [tabHaldane_def, haldaneGrowth_def]; norm_num [p, opBlackTristable])
      (by norm_num [p, opBlackTristable])
  have hl21_1 := (lambda21_le_lambda22 h₂ p.D₁).trans_lt hl22_1
  have hl21_2 := (lambda21_le_lambda22 h₂ p.D₂).trans_lt hl22_2
  have hDm1 : p.D < p.r₁ * tabHaldane tabHaldanePeak := by
    have := gt_tabHaldane_peak_of_535 (y := 51 / 100) (by norm_num)
    simp only [p, opBlackTristable, SerialOpParams.r₁_def]; linarith
  have hDm2 : p.D < p.r₂ * tabHaldane tabHaldanePeak := by
    have := gt_tabHaldane_peak_of_535 (y := 51 / 200) (by norm_num)
    simp only [p, opBlackTristable, SerialOpParams.r₂_def]; linarith
  have hreg : regionBehaviorJ47 tabStoich p tabMonod06 tabHaldane (6 / 10) tabHaldanePeak :=
    ⟨e00_00_les_of h₁ h₂ hs1_min (.inr hl22_1) (.inr hl22_2),
     e00_01_les_of h₁ h₂ hl21_2 hDm2 hs1_min (.inr hl22_1), e00_02_unstable_of h₁ h₂ hl22_2,
     e00_10_absent_of h₁ h₂ hs1_2.le, e00_11_absent_of h₁ h₂ (hs1_2.le.trans (le_max_left _ _)),
     e00_12_absent_of h₁ h₂ (hs1_2.le.trans (le_max_left _ _)), e10_10_absent_of h₁ h₂ hs1_1.le,
     e10_11_absent_of h₁ h₂ (.inl hs1_1.le), e10_12_absent_of h₁ h₂ (.inl hs1_1.le),
     e01_01_les_of h₁ h₂ hl21_1 hDm1 hs1_min, e02_01_unstable_of h₁ h₂ hl22_1,
     e01_11_absent_of h₁ h₂ (.inl hs1_2.le), e02_11_absent_of h₁ h₂ (.inl hs1_2.le),
     e11_11_absent_of h₁ h₂ (hs1_1.le.trans (le_max_left _ _)),
     e12_11_absent_of h₁ h₂ (hs1_1.le.trans (le_max_left _ _))⟩
  exact ⟨hreg, isTristable_of_regionBehaviorJ47 h₁ h₂ hreg⟩

/-- Operating point `D = 0.05, r = 1/3, S₁^{in} = 1000, S₂^{in} = 150` in magenta region
`\mathcal{J}_{20}` (`\mathcal{E}_{10}^{10}`, `\mathcal{E}_{10}^{11}`, `\mathcal{E}_{11}^{11}`). -/
noncomputable def opMagentaTristable : SerialOpParams :=
  ⟨1 / 20, 1 / 3, 1000, 150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Unconditional 4D and 8D magenta coexistence tristability (`regionBehaviorJ20` ∧
`E11_11_SingleLES` ∧ `IsTristable`). -/
theorem isTristable_opMagentaTristable :
    regionBehaviorJ20 tabStoich opMagentaTristable tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      E11_11_SingleLES tabStoich opMagentaTristable tabMonod06 tabHaldane (6 / 10)
        tabHaldanePeak ∧
      IsTristable tabStoich opMagentaTristable tabMonod06 tabHaldane := by
  let q := opMagentaTristable; have h₁ := tabMonod06_isMono; have h₂ := tabHaldane_isInhibited
  have hD₁ : q.D₁ = 3 / 20 := by
    simp [q, opMagentaTristable, SerialOpParams.D₁_def, SerialOpParams.r₁_def]; norm_num
  have hD₂ : q.D₂ = 3 / 40 := by
    simp [q, opMagentaTristable, SerialOpParams.D₂_def, SerialOpParams.r₂_def]; norm_num
  have hl11_eq : lambda1One q tabMonod06 (6 / 10) = ((71 / 30 : ℝ) : WithTop ℝ) := by
    rw [lambda1One_def, lambda1_coe_eq_iff h₁, hD₁, tabMonod06_def, monodGrowth_def]; norm_num
  have hl12_eq : lambda1Two q tabMonod06 (6 / 10) = ((71 / 70 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_coe_eq_iff h₁, hD₂, tabMonod06_def, monodGrowth_def]; norm_num
  have hl11_lt : lambda1One q tabMonod06 (6 / 10) < ↑q.s1In := by
    rw [hl11_eq, WithTop.coe_lt_coe]; norm_num [q, opMagentaTristable]
  have hl12_lt : lambda1Two q tabMonod06 (6 / 10) < ↑q.s1In := by
    rw [hl12_eq, WithTop.coe_lt_coe]; norm_num [q, opMagentaTristable]
  have hmin_lt : min (lambda1One q tabMonod06 (6 / 10)) (lambda1Two q tabMonod06 (6 / 10)) <
      ↑q.s1In := min_lt_of_left_lt hl11_lt
  have hbtwn1 : lambda21One q tabHaldane tabHaldanePeak < ↑q.s2In ∧
      ↑q.s2In < lambda22One q tabHaldane tabHaldanePeak := by
    rw [lambda21One_def, lambda22One_def, ← lt_apply_iff_btwn_lambda2 h₂ q.s2In_nonneg q.D₁_pos,
      hD₁, tabHaldane_def, haldaneGrowth_def]; norm_num [q, opMagentaTristable]
  have hbtwn2 : lambda21Two q tabHaldane tabHaldanePeak < ↑q.s2In ∧
      ↑q.s2In < lambda22Two q tabHaldane tabHaldanePeak := by
    rw [lambda21Two_def, lambda22Two_def, ← lt_apply_iff_btwn_lambda2 h₂ q.s2In_nonneg q.D₂_pos,
      hD₂, tabHaldane_def, haldaneGrowth_def]; norm_num [q, opMagentaTristable]
  have hl21_lt3 : lambda21One q tabHaldane tabHaldanePeak < ((3 : ℝ) : WithTop ℝ) :=
    ((lt_apply_iff_btwn_lambda2 h₂ (by norm_num : (0 : ℝ) ≤ 3) q.D₁_pos).mp
      (by rw [hD₁, tabHaldane_def, haldaneGrowth_def]; norm_num)).1
  have hl22_2_lt : lambda22Two q tabHaldane tabHaldanePeak < ((2500 : ℝ) : WithTop ℝ) := by
    rw [lambda22Two_def, hD₂]; exact lambda22_lt_of_gt_peak
      (by rw [tabHaldane_def, haldaneGrowth_def]; norm_num)
  have hl22_1_lt : lambda22One q tabHaldane tabHaldanePeak < ((2500 : ℝ) : WithTop ℝ) := by
    rw [lambda22One_def, hD₁]; exact lambda22_lt_of_gt_peak
      (by rw [tabHaldane_def, haldaneGrowth_def]; norm_num)
  obtain ⟨l21, hl21_coe⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl21_lt3)
  obtain ⟨l22_1, hl22_1_coe⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl22_1_lt)
  obtain ⟨l22_2, hl22_2_coe⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl22_2_lt)
  have hl21_r := WithTop.coe_lt_coe.mp (hl21_coe ▸ hl21_lt3)
  have hl22_1_r := WithTop.coe_lt_coe.mp (hl22_1_coe ▸ hl22_1_lt)
  have hl22_2_r := WithTop.coe_lt_coe.mp (hl22_2_coe ▸ hl22_2_lt)
  have hF12_lt : F12 tabStoich q tabMonod06 tabHaldane (6 / 10) tabHaldanePeak < ↑q.s1In := by
    rw [F12_def, hl11_eq, ← hl22_1_coe, Fcurve_coe_coe, WithTop.coe_lt_coe, tabStoich_k₁,
      tabStoich_k₂]; norm_num [q, opMagentaTristable]; linarith
  have hF22_lt : F22 tabStoich q tabMonod06 tabHaldane (6 / 10) tabHaldanePeak < ↑q.s1In := by
    rw [F22_def, hl12_eq, ← hl22_2_coe, Fcurve_coe_coe, WithTop.coe_lt_coe, tabStoich_k₁,
      tabStoich_k₂]; norm_num [q, opMagentaTristable]; linarith
  have hF11_lt := (F11_le_F12 h₂).trans_lt hF12_lt; have hF21_lt := (F21_le_F22 h₂).trans_lt hF22_lt
  have hphi2 := zero_lt_phi2_of_max_F22_lambda1One_lt (sc := tabStoich) h₁ hl11_lt hF22_lt
  have hphi1 := hphi2.trans_le (phi2_le_phi1 h₂)
  have hDm1 : q.D < q.r₁ * tabHaldane tabHaldanePeak := by
    have := gt_tabHaldane_peak_of_535 (y := 3 / 20) (by norm_num)
    simp only [q, opMagentaTristable, SerialOpParams.r₁_def]; linarith
  have hDm2 : q.D < q.r₂ * tabHaldane tabHaldanePeak := by
    have := gt_tabHaldane_peak_of_535 (y := 3 / 40) (by norm_num)
    simp only [q, opMagentaTristable, SerialOpParams.r₂_def]; linarith
  have hstab11 := e11_11_stabilizable_of (sc := tabStoich) h₁ h₂ (max_lt hl11_lt hF11_lt) hDm1
  have hreg : regionBehaviorJ20 tabStoich q tabMonod06 tabHaldane (6 / 10) tabHaldanePeak :=
    ⟨e00_00_unstable_of h₁ h₂ (.inl hmin_lt), e00_01_unstable_of h₁ h₂ hbtwn2.1 (.inl hmin_lt),
     e00_02_absent_of h₁ h₂ hbtwn2.2.le, e00_10_unstable_of h₁ h₂ hl12_lt (.inl hl11_lt),
     e00_11_unstable_of h₁ h₂ (max_lt hl12_lt hF21_lt) (.inl hl11_lt),
     e00_12_unstable_of h₁ h₂ (max_lt hl12_lt hF22_lt),
     e10_10_les_of h₁ h₂ hl11_lt (.inr (.inr hF12_lt)) (.inr hphi2),
     e10_11_les_of h₁ h₂ hl11_lt hphi1 hDm2 (.inr (.inr hF12_lt)),
     e10_12_unstable_of h₁ h₂ hl11_lt hphi2, e01_01_unstable_of h₁ h₂ hbtwn1.1 hmin_lt,
     e02_01_absent_of h₁ h₂ hbtwn1.2.le, e01_11_unstable_of h₁ h₂ hl12_lt hbtwn1.1 hl11_lt,
     e02_11_absent_of h₁ h₂ (.inr hbtwn1.2.le), hstab11,
     e12_11_unstable_of h₁ h₂ (max_lt hl11_lt hF12_lt)⟩
  have hx12_ub := (x12SolE10_mem_Ioo (sc := tabStoich) h₁ hl11_lt).2
  have hxm : x2m tabStoich q tabHaldanePeak (x12SolE10 tabStoich q tabMonod06 (6 / 10)) ≤
      x21R (eqE11_11At tabStoich q tabMonod06 tabHaldane (6 / 10) tabHaldanePeak 0) := by
    rw [x2m_def, x21R_eqE11_11At, F11_def, hl11_eq, ← hl21_coe, Fcurve_coe_coe, WithTop.untopD_coe]
    rw [tabStoich_k₁] at hx12_ub; rw [tabStoich_k₁, tabStoich_k₂, tabStoich_k₃]
    have := tabHaldanePeak_bounds.1; norm_num [q, opMagentaTristable] at hx12_ub ⊢; linarith
  have hsingle := e11_11_singleLES_of_stabilizable_x2m_le h₁ h₂ hstab11 hxm
  exact ⟨hreg, hsingle, isTristable_of_regionBehaviorJ20 h₁ h₂ hreg hsingle⟩

end Papers.arxiv_2408_04984
