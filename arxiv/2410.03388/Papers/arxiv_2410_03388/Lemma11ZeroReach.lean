module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Tetenov, Dmitry Drozdov, "On the
   intersection of fractal cubes", arXiv:2410.03388, https://arxiv.org/abs/2410.03388. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03388.DimensionMeasure

/-!
# Lemma 11 at the Origin and Literal Counterexample (Section 3.3, Part 2a)

This module formalizes the zero-source case of Lemma 11 (`230823.tex:636`) of Tetenov and Drozdov
(`arXiv:2410.03388`):
1. Counterexample (`lemma11_literal_counterexample`) to the literal statement of Lemma 11
   (`230823.tex:636`), which omits the strict reachability hypothesis $0 \prec \bm{\alpha}$.
2. Repaired Lemma 11 at the origin (`interSet_hausdorffMeasure_eq_top_of_zero_reach`): Case 1
   direct bridge $d_1 \in G_{0\bm{\alpha}}$ and Case 2 $p$-th refinement reduction via base-$n$
   injectivity and Lemma `Dap`.
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_03388

public section

/-! ### Counterexample to Literal Lemma 11 (`230823.tex:636`) -/

/-- Counterexample to literal Lemma 11 (`230823.tex:636`): the printed statement omits the
strict reachability hypothesis $0 \prec \bm{\alpha}$. Taking $k = 2$, $n = 4$,
$D_1 = \{(0,0),(0,2),(3,0),(3,2)\}$, $D_2 = \{(0,0),(0,1),(0,2),(0,3)\}$,
$\bm{\alpha} = (1, 0) \ne 0$, and $l = 2$ gives $\#G_0 = \#G_{\bm{\alpha}} = 2$ and
$\#G_{\bm{\beta}} \le 2$ for every $\bm{\beta} \succ 0$ (with $0 \prec (0,-1)$ nonempty and
$\#G_{(0,-1)} = 1$), yet $F_0$ has finite $\log_4 2$-dimensional Hausdorff measure. -/
theorem lemma11_literal_counterexample :
    ∃ (k n : ℕ) (_ : 2 ≤ n) (D₁ D₂ : Finset (Fin k → ℤ))
      (_ : IsDigitSet n D₁) (_ : IsDigitSet n D₂) (α : FaceCode k) (l : ℕ),
      α ≠ 0 ∧ 1 ≤ l ∧
      (interDigit n D₁ D₂ 0).card = l ∧
      (interDigit n D₁ D₂ α).card = l ∧
      (∀ β : FaceCode k, structReach n D₁ D₂ 0 β → (interDigit n D₁ D₂ β).card ≤ l) ∧
      μH[Real.log (l : ℝ) / Real.log (n : ℝ)] (interSet n D₁ D₂ 0) < ⊤ := by
  let p2 : ℤ → ℤ → Fin 2 → ℤ := fun a b i ↦ if i = 0 then a else b
  let D₁ : Finset (Fin 2 → ℤ) := {p2 0 0, p2 0 2, p2 3 0, p2 3 2}
  let D₂ : Finset (Fin 2 → ℤ) := {p2 0 0, p2 0 1, p2 0 2, p2 0 3}
  let α : FaceCode 2 := ⟨p2 1 0, fun i ↦ by fin_cases i <;> simp [p2]⟩
  let β₀ : FaceCode 2 := ⟨p2 0 (-1), fun i ↦ by fin_cases i <;> simp [p2]⟩
  let β₁ : FaceCode 2 := ⟨p2 0 1, fun i ↦ by fin_cases i <;> simp [p2]⟩
  have hn : 2 ≤ 4 := by omega
  have hD₁ : IsDigitSet 4 D₁ := by
    rw [isDigitSet_iff]
    intro d hd i
    simp only [D₁, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [p2]
  have hD₂ : IsDigitSet 4 D₂ := by
    rw [isDigitSet_iff]
    intro d hd i
    simp only [D₂, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [p2]
  have hα_ne : α ≠ 0 := by
    intro h
    have h0 := congr_arg (fun c : FaceCode 2 ↦ c.val 0) h
    norm_num [α, p2] at h0
  have hD₁_coord : ∀ d ∈ D₁, (d 0 = 0 ∨ d 0 = 3) ∧ (d 1 = 0 ∨ d 1 = 2) := by
    intro d hd
    simp only [D₁, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp [p2]
  have hD₂_coord : ∀ d ∈ D₂, d 0 = 0 ∧ 0 ≤ d 1 ∧ d 1 ≤ 3 := by
    intro d hd
    simp only [D₂, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp [p2]
  have hp2_00_02 : p2 0 0 ≠ p2 0 2 := by
    intro h; have h1 := congr_fun h 1; norm_num [p2] at h1
  have hp2_30_32 : p2 3 0 ≠ p2 3 2 := by
    intro h; have h1 := congr_fun h 1; norm_num [p2] at h1
  have hG0_eq : interDigit 4 D₁ D₂ 0 = {p2 0 0, p2 0 2} := by
    ext d
    rw [interDigit_zero, Finset.mem_inter]
    constructor
    · rintro ⟨hd1, hd2⟩
      have hd20 := (hD₂_coord d hd2).1
      simp only [D₁, Finset.mem_insert, Finset.mem_singleton] at hd1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hd1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp [p2] at hd20
      · simp [p2] at hd20
    · intro hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> simp [D₁, D₂]
  have hG0_card : (interDigit 4 D₁ D₂ 0).card = 2 := by
    rw [hG0_eq, Finset.card_pair hp2_00_02]
  have hGα_eq : interDigit 4 D₁ D₂ α = {p2 3 0, p2 3 2} := by
    ext d
    rw [mem_interDigit_iff]
    constructor
    · rintro ⟨hd1, hd2⟩
      have hd20 := (hD₂_coord _ hd2).1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α, p2] at hd20
      simp only [D₁, Finset.mem_insert, Finset.mem_singleton] at hd1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hd1 with rfl | rfl | rfl | rfl
      · simp [p2] at hd20
      · simp [p2] at hd20
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · refine ⟨by simp [D₁], ?_⟩
        have hsub : p2 3 0 - (((4 : ℕ) : ℤ) - 1) • α.val = p2 0 0 := by
          ext i; fin_cases i <;> simp [α, p2]
        rw [hsub]; simp [D₂]
      · refine ⟨by simp [D₁], ?_⟩
        have hsub : p2 3 2 - (((4 : ℕ) : ℤ) - 1) • α.val = p2 0 2 := by
          ext i; fin_cases i <;> simp [α, p2]
        rw [hsub]; simp [D₂]
  have hGα_card : (interDigit 4 D₁ D₂ α).card = 2 := by
    rw [hGα_eq, Finset.card_pair hp2_30_32]
  have hG_le : ∀ β : FaceCode 2, (interDigit 4 D₁ D₂ β).card ≤ 2 := by
    intro β
    rcases β.prop 0 with h0 | h0 | h0
    · have hemp : interDigit 4 D₁ D₂ β = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        rw [mem_interDigit_iff] at hd
        have hd1 := (hD₁_coord d hd.1).1
        have hd2 := (hD₂_coord _ hd.2).1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0] at hd2
        omega
      rw [hemp]; simp
    · have hsub : interDigit 4 D₁ D₂ β ⊆ {p2 0 0, p2 0 2} := by
        intro d hd
        rw [mem_interDigit_iff] at hd
        have hd2 := (hD₂_coord _ hd.2).1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, sub_zero] at hd2
        have hd1 := hd.1
        simp only [D₁, Finset.mem_insert, Finset.mem_singleton] at hd1
        rcases hd1 with rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · simp [p2] at hd2
        · simp [p2] at hd2
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : interDigit 4 D₁ D₂ β ⊆ {p2 3 0, p2 3 2} := by
        intro d hd
        rw [mem_interDigit_iff] at hd
        have hd2 := (hD₂_coord _ hd.2).1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0] at hd2
        have hd1 := hd.1
        simp only [D₁, Finset.mem_insert, Finset.mem_singleton] at hd1
        rcases hd1 with rfl | rfl | rfl | rfl
        · simp [p2] at hd2
        · simp [p2] at hd2
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hStep : ∀ u v : FaceCode 2, (u = 0 ∨ u = β₀) → u ≠ v →
      structEdge 4 D₁ D₂ u v → v = β₀ := by
    rintro u v (rfl | rfl) huv hedge
    · obtain ⟨d, hd⟩ := (structEdge_iff.mp hedge).2.1
      rw [mem_edgeDigit_iff] at hd
      have hd1 := (hD₁_coord d hd.1).1
      have hd2 := (hD₂_coord _ hd.2).1
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, FaceCode.zero_val,
        mul_zero, sub_zero] at hd2
      have hv0 : v.val 0 = 0 := by
        rcases v.prop 0 with h0 | h0 | h0 <;> omega
      rcases v.prop 1 with hv1 | hv1 | hv1
      · ext i; fin_cases i <;> simp [β₀, p2, hv0, hv1]
      · exfalso; apply huv; ext i; fin_cases i <;> simp [hv0, hv1]
      · exfalso
        have hv_eq : v = β₁ := by ext i; fin_cases i <;> simp [β₁, p2, hv0, hv1]
        have hf_emp : faceDigitSet 4 β₁ D₁ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rw [mem_faceDigitSet_iff] at he
          have he1 := (hD₁_coord e he.1).2
          have he3 := (he.2 1).1 (by simp [β₁, p2])
          omega
        have hF_emp : interSet 4 D₁ D₂ β₁ = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro x hx
          have hx1 := ((interSet_eq_inter_faceCube hn hD₁ hD₂ β₁) ▸ hx).1
          rw [(fractalCube_inter_faceCube hn hD₁ β₁).1, hf_emp, fractalCube_empty] at hx1
          exact hx1
        obtain ⟨x, hx⟩ := (structEdge_iff.mp hedge).2.2
        rw [hv_eq, hF_emp] at hx
        exact hx
    · have hv1 : v.val 1 = -1 := by
        have h1 := FaceCode.le_iff.mp (structEdge_iff.mp hedge).1 1 (by simp [β₀, p2])
        rw [← h1]
        simp [β₀, p2]
      have hv0_ne : v.val 0 ≠ 0 := by
        intro hv0
        apply huv
        ext i; fin_cases i <;> simp [β₀, p2, hv0, hv1]
      obtain ⟨d, hd⟩ := (structEdge_iff.mp hedge).2.1
      rw [mem_edgeDigit_iff] at hd
      have hd1 := (hD₁_coord d hd.1).1
      have hd2 := (hD₂_coord _ hd.2).1
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, β₀, p2] at hd2
      rcases v.prop 0 with h0 | h0 | h0 <;> omega
  have hReach_aux : ∀ u β : FaceCode 2, (u = 0 ∨ u = β₀) →
      structReach 4 D₁ D₂ u β → β = β₀ := by
    intro u β hu h
    rw [structReach_iff] at h
    induction h using Relation.TransGen.head_induction_on with
    | single h1 => exact hStep _ _ hu h1.1 h1.2
    | head h1 _ ih => exact ih (Or.inr (hStep _ _ hu h1.1 h1.2))
  have hReach_0 : ∀ β : FaceCode 2, structReach 4 D₁ D₂ 0 β → β = β₀ :=
    fun β h ↦ hReach_aux 0 β (Or.inl rfl) h
  have hNoStep_β₀ : ∀ v : FaceCode 2, β₀ ≠ v → ¬ structEdge 4 D₁ D₂ β₀ v :=
    fun v huv hedge ↦ huv (hStep β₀ v (Or.inr rfl) huv hedge).symm
  have hNo_β₀ : ∀ γ : FaceCode 2, ¬ structReach 4 D₁ D₂ β₀ γ := by
    intro γ h
    rw [structReach_iff] at h
    have haux : ∀ a : FaceCode 2,
        Relation.TransGen (fun u v ↦ u ≠ v ∧ structEdge 4 D₁ D₂ u v) a γ →
        a = β₀ → False := by
      intro a ha
      induction ha using Relation.TransGen.head_induction_on with
      | single h1 => intro heq; subst heq; exact hNoStep_β₀ _ h1.1 h1.2
      | head h1 _ _ => intro heq; subst heq; exact hNoStep_β₀ _ h1.1 h1.2
    exact haux β₀ h rfl
  have hGβ₀_le : (interDigit 4 D₁ D₂ β₀).card ≤ 1 := by
    have hsub : interDigit 4 D₁ D₂ β₀ ⊆ {p2 0 0} := by
      intro d hd
      rw [mem_interDigit_iff] at hd
      have hd2 := hD₂_coord _ hd.2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, β₀, p2] at hd2
      have hd1 := hd.1
      simp only [D₁, Finset.mem_insert, Finset.mem_singleton] at hd1
      rcases hd1 with rfl | rfl | rfl | rfl
      · exact Finset.mem_singleton_self _
      · exfalso; simp [p2] at hd2
      · exfalso; simp [p2] at hd2
      · exfalso; simp [p2] at hd2
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  have hnu_β₀ : nuDeg 4 D₁ D₂ β₀ ≤ 1 := by
    classical
    rw [nuDeg_def, Finset.sup_le_iff]
    intro γ hγ
    rcases structReachEq_iff.mp (Finset.mem_filter.mp hγ).2 with rfl | hreach
    · exact hGβ₀_le
    · exact absurd hreach (hNo_β₀ γ)
  have hdimExp_β₀ : dimExp 4 D₁ D₂ β₀ = 0 := by
    have h01 : nuDeg 4 D₁ D₂ β₀ = 0 ∨ nuDeg 4 D₁ D₂ β₀ = 1 := by omega
    rcases h01 with h0 | h1
    · simp [dimExp_def, h0]
    · simp [dimExp_def, h1]
  have htail_dim : dimH (interTail 4 D₁ D₂ 0) ≤ 0 := by
    rw [interTail_def, dimH_iUnion]
    refine iSup_le fun β ↦ ?_
    rw [dimH_iUnion]
    refine iSup_le fun h0β ↦ ?_
    rcases hReach_0 β h0β with rfl
    refine (dimH_structOp_le hn D₁ D₂ 0 β₀ _).trans ?_
    rw [interSet_dimH hn hD₁ hD₂ β₀, hdimExp_β₀, ENNReal.ofReal_zero]
  let s : ℝ := Real.log (2 : ℝ) / Real.log (4 : ℝ)
  have hs_pos : 0 < s := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  let sNN : ℝ≥0 := ⟨s, hs_pos.le⟩
  have hs_coe : (sNN : ℝ) = s := rfl
  have hsNN_pos : 0 < sNN := NNReal.coe_pos.mp hs_pos
  have hB_zero : μH[s] (interTail 4 D₁ D₂ 0) = 0 := by
    have hlt : dimH (interTail 4 D₁ D₂ 0) < (sNN : ℝ≥0∞) :=
      htail_dim.trans_lt (ENNReal.coe_pos.mpr hsNN_pos)
    rw [← hs_coe]
    exact hausdorffMeasure_of_dimH_lt hlt
  have hQ_lt : μH[s] (fractalCube 4 (interDigit 4 D₁ D₂ 0)) < ⊤ := by
    have hG0_ne : (interDigit 4 D₁ D₂ 0).Nonempty := ⟨p2 0 0, by rw [hG0_eq]; simp⟩
    have hs_eq : Real.log ((interDigit 4 D₁ D₂ 0).card : ℝ) / Real.log (4 : ℝ) = s := by
      rw [hG0_card]; norm_num [s]
    rw [← hs_eq]
    exact (fractalCube_interDigit_hausdorffMeasure_pos_and_lt_top hn hD₁ 0 hG0_ne).2
  have hU_zero :
      μH[s] (⋃ m : ℕ, (digitOp 4 (interDigit 4 D₁ D₂ 0))^[m] (interTail 4 D₁ D₂ 0)) = 0 := by
    refine le_zero_iff.mp ((measure_iUnion_le _).trans ?_)
    have hterm :
        ∀ m : ℕ, μH[s] ((digitOp 4 (interDigit 4 D₁ D₂ 0))^[m] (interTail 4 D₁ D₂ 0)) = 0 :=
      fun m ↦ le_zero_iff.mp
        ((hausdorffMeasure_digitOp_iterate_le hn _ hs_pos.le _ m).trans
          (by rw [hB_zero, mul_zero]))
    simp only [hterm, tsum_zero, le_rfl]
  refine ⟨2, 4, hn, D₁, D₂, hD₁, hD₂, α, 2, hα_ne, by omega, hG0_card, hGα_card,
    fun β _ ↦ hG_le β, ?_⟩
  have hs_cast : Real.log ((2 : ℕ) : ℝ) / Real.log ((4 : ℕ) : ℝ) = s := by norm_num [s]
  rw [hs_cast, interSet_eq_fractalCube_union_iUnion_digitOp hn hD₁ hD₂ 0]
  exact lt_of_le_of_lt (measure_union_le _ _) (by rw [hU_zero, add_zero]; exact hQ_lt)

/-! ### Case 1 of Repaired Lemma 11: Direct Edge $d_1 \in G_{0\bm{\alpha}}$ -/

lemma ennreal_card_mul_inv_rpow_eq_one {n l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l) :
    (l : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) ^ (Real.log (l : ℝ) / Real.log (n : ℝ)) = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hrpow : ((n : ℝ)⁻¹) ^ (Real.log (l : ℝ) / Real.log (n : ℝ)) = (l : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hn_pos), Real.log_inv]
    rw [show -Real.log (n : ℝ) * (Real.log (l : ℝ) / Real.log (n : ℝ)) = -Real.log (l : ℝ)
      by field_simp [hlogn_pos.ne']]
    rw [Real.exp_neg, Real.exp_log hl_pos]
  rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hn_pos), hrpow,
    ENNReal.ofReal_inv_of_pos hl_pos, ENNReal.ofReal_natCast]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
    (ENNReal.natCast_ne_top (n := l))

private lemma fractalCube_interDigit_subset_faceCube {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k) :
    fractalCube n (interDigit n D₁ D₂ α) ⊆ faceCube α := by
  have hG : interDigit n D₁ D₂ α ⊆ faceDigitSet n α D₁ := by
    rw [← faceDigitSet_inter_eq_interDigit hD₁ hD₂ α]
    exact Finset.inter_subset_left
  have hsub1 : fractalCube n (interDigit n D₁ D₂ α) ⊆ fractalCube n (faceDigitSet n α D₁) :=
    fractalCube_mono hn hG (isDigitSet_iff.mpr fun d hd ↦
      isDigitSet_iff.mp hD₁ d (mem_faceDigitSet_iff.mp hd).1)
  rw [← (fractalCube_inter_faceCube hn hD₁ α).1] at hsub1
  exact fun _ hx ↦ (hsub1 hx).2

private lemma digitWordMap_mem_unitCube {k n : ℕ} (hn : 2 ≤ n)
    {D : Finset (Fin k → ℤ)} (hD : IsDigitSet n D) :
    ∀ (w : List (Fin k → ℤ)), (∀ g ∈ w, g ∈ D) →
      ∀ x ∈ unitCube k, digitWordMap n w x ∈ unitCube k
  | [], _, x, hx => by simpa using hx
  | g :: u, hw, x, hx => by
    rw [digitWordMap_cons, Function.comp_apply]
    have hg : g ∈ D := hw g List.mem_cons_self
    have hu : digitWordMap n u x ∈ unitCube k :=
      digitWordMap_mem_unitCube hn hD u (fun a ha ↦ hw a (List.mem_cons_of_mem g ha)) x hx
    exact digitSim_mapsTo_unitCube hn (isDigitSet_iff.mp hD g hg) hu

private lemma digitWordMap_coord_lt_one {k n : ℕ} (hn : 2 ≤ n)
    {D : Finset (Fin k → ℤ)} (hD : IsDigitSet n D) {i : Fin k} :
    ∀ (w : List (Fin k → ℤ)), (∀ g ∈ w, g ∈ D) →
      ∀ x : EuclideanSpace ℝ (Fin k), x i < 1 → digitWordMap n w x i < 1
  | [], _, x, hx => by simpa using hx
  | g :: u, hw, x, hx => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hg : g ∈ D := hw g List.mem_cons_self
    have hgi : (g i : ℝ) ≤ (n : ℝ) - 1 :=
      by exact_mod_cast Int.le_sub_one_of_lt (isDigitSet_iff.mp hD g hg i).2
    have ih : digitWordMap n u x i < 1 :=
      digitWordMap_coord_lt_one hn hD u (fun a ha ↦ hw a (List.mem_cons_of_mem g ha)) x hx
    rw [digitWordMap_cons, Function.comp_apply, digitSim_apply, PiLp.smul_apply, PiLp.add_apply,
      toEuc_apply, smul_eq_mul]
    exact (inv_mul_lt_iff₀ hn_pos).mpr (by linarith)

private lemma digitWordMap_coord_pos {k n : ℕ} (hn : 2 ≤ n)
    {D : Finset (Fin k → ℤ)} (hD : IsDigitSet n D) {i : Fin k} :
    ∀ (w : List (Fin k → ℤ)), (∀ g ∈ w, g ∈ D) →
      ∀ x : EuclideanSpace ℝ (Fin k), 0 < x i → 0 < digitWordMap n w x i
  | [], _, x, hx => by simpa using hx
  | g :: u, hw, x, hx => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hg : g ∈ D := hw g List.mem_cons_self
    have hgi : (0 : ℝ) ≤ (g i : ℝ) :=
      by exact_mod_cast (isDigitSet_iff.mp hD g hg i).1
    have ih : 0 < digitWordMap n u x i :=
      digitWordMap_coord_pos hn hD u (fun a ha ↦ hw a (List.mem_cons_of_mem g ha)) x hx
    rw [digitWordMap_cons, Function.comp_apply, digitSim_apply, PiLp.smul_apply, PiLp.add_apply,
      toEuc_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hn_pos) (by linarith)

private lemma digitWordMap_pow_mul_coord {k n : ℕ} (hn : 2 ≤ n) (i : Fin k) :
    ∀ (w : List (Fin k → ℤ)) (x : EuclideanSpace ℝ (Fin k)),
      ∃ Z : ℤ, (n : ℝ) ^ w.length * digitWordMap n w x i = x i + (Z : ℝ)
  | [], x => ⟨0, by simp⟩
  | g :: u, x => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨Z, hZ⟩ := digitWordMap_pow_mul_coord hn i u x
    refine ⟨Z + (n : ℤ) ^ u.length * g i, ?_⟩
    rw [digitWordMap_cons, Function.comp_apply, List.length_cons, pow_succ, mul_assoc,
      digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hn_pos.ne', mul_add, hZ]
    push_cast
    ring

private lemma isCompact_digitOp_iterate {k n : ℕ} (D : Finset (Fin k → ℤ))
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : IsCompact A) (m : ℕ) :
    IsCompact ((digitOp n D)^[m] A) := by
  induction m with
  | zero => simpa using hA
  | succ m ih =>
    rw [Function.iterate_succ_apply', digitOp_apply]
    refine D.isCompact_biUnion fun d _ ↦ ih.image ?_
    rw [digitSim_def]
    exact (continuous_const_smul ((n : ℝ)⁻¹)).comp (continuous_id.add continuous_const)

private lemma lemma11_case1 {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) {α : FaceCode k} (hα : α ≠ 0)
    {l : ℕ} (hl : 1 ≤ l) (hG0 : (interDigit n D₁ D₂ 0).card = l)
    (hGα : (interDigit n D₁ D₂ α).card = l)
    {d₁ : Fin k → ℤ} (hd₁ : d₁ ∈ edgeDigit n D₁ D₂ 0 α) :
    μH[Real.log (l : ℝ) / Real.log (n : ℝ)] (interSet n D₁ D₂ 0) = ⊤ := by
  let s : ℝ := Real.log (l : ℝ) / Real.log (n : ℝ)
  let G₀ := interDigit n D₁ D₂ 0
  let Gα := interDigit n D₁ D₂ α
  let Qα := fractalCube n Gα
  let T₀ := digitOp n G₀
  let B := digitSim n d₁ '' Qα
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hG0_digit : IsDigitSet n G₀ := isDigitSet_interDigit hD₁ 0
  have hGα_digit : IsDigitSet n Gα := isDigitSet_interDigit hD₁ α
  have hGα_ne : Gα.Nonempty := Finset.card_pos.mp (by dsimp only [Gα]; omega)
  have hd₁_mem : d₁ ∈ D₁ ∧ d₁ + α.val ∈ D₂ := by
    have h := mem_edgeDigit_iff.mp hd₁
    have h0 : (0 : FaceCode k).val = 0 := by ext i; rfl
    simpa [h0] using h
  have hB_sub : B ⊆ interSet n D₁ D₂ 0 := by
    refine Subset.trans (image_mono (fractalCube_interDigit_subset_interSet hn hD₁ hD₂ α)) ?_
    refine Subset.trans ?_ (structOp_interSet_subset hn hD₁ hD₂ (FaceCode.zero_le α))
    rw [structOp_apply]
    exact fun x hx ↦ mem_iUnion₂.mpr ⟨d₁, hd₁, hx⟩
  have hT_sub : ∀ m : ℕ, T₀^[m] B ⊆ interSet n D₁ D₂ 0 := by
    intro m
    induction m with
    | zero => exact hB_sub
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine Subset.trans (digitOp_mono ih) ?_
      have heq : digitOp n G₀ (interSet n D₁ D₂ 0) =
          structOp n D₁ D₂ 0 0 (interSet n D₁ D₂ 0) := by
        rw [structOp_apply, ← interDigit_def, digitOp_apply]
      change digitOp n G₀ (interSet n D₁ D₂ 0) ⊆ interSet n D₁ D₂ 0
      rw [heq]
      exact structOp_interSet_subset hn hD₁ hD₂ (FaceCode.zero_le 0)
  have hQ_sub_face : Qα ⊆ faceCube α := fractalCube_interDigit_subset_faceCube hn hD₁ hD₂ α
  have hB_unit : B ⊆ unitCube k := by
    rintro _ ⟨y, hyQ, rfl⟩
    exact digitSim_mapsTo_unitCube hn (isDigitSet_iff.mp hD₁ d₁ hd₁_mem.1)
      (fractalCube_subset_unitCube hn hGα_digit hyQ)
  have hTm_unit : ∀ m : ℕ, T₀^[m] B ⊆ unitCube k := by
    intro m z hz
    rw [digitOp_iterate_eq_biUnion_wordMap] at hz
    rcases mem_iUnion₂.mp hz with ⟨w, ⟨_, hw⟩, b, hbB, rfl⟩
    exact digitWordMap_mem_unitCube hn hG0_digit w hw b (hB_unit hbB)
  have hcoord_open : ∀ (i : Fin k) (m : ℕ),
      (∀ z ∈ T₀^[m] B, z i < 1) ∨ (∀ z ∈ T₀^[m] B, 0 < z i) := by
    intro i m
    have hd₁i := isDigitSet_iff.mp hD₁ d₁ hd₁_mem.1 i
    rcases lt_or_eq_of_le (Int.le_sub_one_of_lt hd₁i.2) with hlt | heq
    · left
      intro z hz
      rw [digitOp_iterate_eq_biUnion_wordMap] at hz
      rcases mem_iUnion₂.mp hz with ⟨w, ⟨_, hw⟩, b, ⟨y, hyQ, rfl⟩, rfl⟩
      refine digitWordMap_coord_lt_one hn hG0_digit w hw _ ?_
      have hyi := (mem_unitCube_iff.mp (fractalCube_subset_unitCube hn hGα_digit hyQ) i).2
      have hd₁Z : d₁ i ≤ (n : ℤ) - 2 := by omega
      have hd₁R : (d₁ i : ℝ) ≤ (n : ℝ) - 2 := by exact_mod_cast hd₁Z
      rw [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul]
      exact (inv_mul_lt_iff₀ hn_pos).mpr (by linarith)
    · right
      intro z hz
      rw [digitOp_iterate_eq_biUnion_wordMap] at hz
      rcases mem_iUnion₂.mp hz with ⟨w, ⟨_, hw⟩, b, ⟨y, hyQ, rfl⟩, rfl⟩
      refine digitWordMap_coord_pos hn hG0_digit w hw _ ?_
      have hyi := (mem_unitCube_iff.mp (fractalCube_subset_unitCube hn hGα_digit hyQ) i).1
      have hd₁R : (0 : ℝ) < (d₁ i : ℝ) := by
        have hposZ : 0 < d₁ i := by omega
        exact_mod_cast hposZ
      rw [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hn_pos) (by linarith)
  have hB_compact : IsCompact B :=
    (isCompact_fractalCube Gα).image (isContractingSimilarity_digitSim hn d₁).continuous
  have hTm_compact : ∀ m : ℕ, IsCompact (T₀^[m] B) := isCompact_digitOp_iterate G₀ hB_compact
  have hbranch_disj : ∀ m : ℕ,
      (G₀ : Set (Fin k → ℤ)).PairwiseDisjoint fun g ↦ digitSim n g '' (T₀^[m] B) := by
    intro m g₁ hg₁ g₂ hg₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hzeq⟩
    have hex_i : ∃ i : Fin k, g₁ i ≠ g₂ i := by
      by_contra hnone
      apply hne
      ext i
      push Not at hnone
      exact hnone i
    obtain ⟨i, hi⟩ := hex_i
    have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin k) ↦ z i) hzeq
    simp only [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul] at hcoord
    have hmul := congr_arg ((n : ℝ) * ·) hcoord
    rw [mul_inv_cancel_left₀ hn_pos.ne', mul_inv_cancel_left₀ hn_pos.ne'] at hmul
    have hz₁i := mem_unitCube_iff.mp (hTm_unit m hz₁) i
    have hz₂i := mem_unitCube_iff.mp (hTm_unit m hz₂) i
    have hdiff : z₁ i - z₂ i = ((g₂ i - g₁ i : ℤ) : ℝ) := by push_cast; linarith
    have hneZ : g₂ i - g₁ i ≠ 0 := sub_ne_zero.mpr hi.symm
    have hcases : (z₁ i = 0 ∧ z₂ i = 1) ∨ (z₁ i = 1 ∧ z₂ i = 0) := by
      rcases lt_or_gt_of_ne hneZ with hltZ | hgtZ
      · have hleZ : g₂ i - g₁ i ≤ -1 := by omega
        have hleR : z₁ i - z₂ i ≤ -1 := hdiff ▸ (by exact_mod_cast hleZ)
        exact Or.inl ⟨by linarith [hz₁i.1, hz₂i.2], by linarith [hz₁i.1, hz₂i.2]⟩
      · have hgeZ : 1 ≤ g₂ i - g₁ i := by omega
        have hgeR : (1 : ℝ) ≤ z₁ i - z₂ i := hdiff ▸ (by exact_mod_cast hgeZ)
        exact Or.inr ⟨by linarith [hz₁i.2, hz₂i.1], by linarith [hz₁i.2, hz₂i.1]⟩
    rcases hcoord_open i m with hlt1 | hpos0
    · rcases hcases with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
      · exact (hlt1 z₂ hz₂).ne hz2
      · exact (hlt1 z₁ hz₁).ne hz1
    · rcases hcases with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
      · exact (hpos0 z₁ hz₁).ne' hz1
      · exact (hpos0 z₂ hz₂).ne' hz2
  have hs0 : 0 ≤ s := by
    have hl_ge : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact div_nonneg (Real.log_nonneg hl_ge) (Real.log_pos hn_gt).le
  have hTm_meas : ∀ m : ℕ, μH[s] (T₀^[m] B) = μH[s] B := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [T₀]
      rw [digitOp_apply]
      rw [measure_biUnion_finset (hbranch_disj m) fun g _ ↦
        ((hTm_compact m).image (isContractingSimilarity_digitSim hn g).continuous).measurableSet]
      have hsum : ∑ g ∈ G₀, μH[s] (digitSim n g '' (T₀^[m] B)) =
          (G₀.card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) ^ s * μH[s] (T₀^[m] B) := by
        calc ∑ g ∈ G₀, μH[s] (digitSim n g '' (T₀^[m] B))
            = ∑ _g ∈ G₀, ENNReal.ofReal ((n : ℝ)⁻¹) ^ s * μH[s] (T₀^[m] B) := by
              refine Finset.sum_congr rfl fun g _ ↦ ?_
              exact hausdorffMeasure_digitSim_image hn g hs0 _
          _ = (G₀.card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) ^ s * μH[s] (T₀^[m] B) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      rw [hsum, hG0, ennreal_card_mul_inv_rpow_eq_one hn hl, one_mul, ih]
  have hex_j : ∃ j : Fin k, α.val j ≠ 0 := by
    by_contra hnone
    apply hα
    ext j
    push Not at hnone
    exact hnone j
  obtain ⟨j, hj⟩ := hex_j
  have hB_frac : ∀ b ∈ B, ∃ M : ℤ, 0 < M ∧ M < (n : ℤ) ∧ b j = (M : ℝ) / (n : ℝ) := by
    rintro _ ⟨y, hyQ, rfl⟩
    have hyface := (mem_faceCube_iff.mp (hQ_sub_face hyQ)).2 j
    have hd₁j := isDigitSet_iff.mp hD₁ d₁ hd₁_mem.1 j
    have hd₂j := isDigitSet_iff.mp hD₂ (d₁ + α.val) hd₁_mem.2 j
    simp only [Pi.add_apply] at hd₂j
    rcases α.prop j with haj | haj | haj
    · have hy0 : y j = 0 := hyface.2 haj
      refine ⟨d₁ j, by omega, hd₁j.2, ?_⟩
      rw [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul, hy0, zero_add,
        div_eq_inv_mul]
    · exact absurd haj hj
    · have hy1 : y j = 1 := hyface.1 haj
      refine ⟨d₁ j + 1, by omega, by omega, ?_⟩
      rw [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul, hy1]
      push_cast
      rw [div_eq_inv_mul, add_comm]
  have hTm_not_int : ∀ m : ℕ, ∀ z ∈ T₀^[m] B,
      (∀ K : ℤ, (n : ℝ) ^ m * z j ≠ (K : ℝ)) ∧
        (∃ K : ℤ, (n : ℝ) ^ (m + 1) * z j = (K : ℝ)) := by
    intro m z hz
    rw [digitOp_iterate_eq_biUnion_wordMap] at hz
    rcases mem_iUnion₂.mp hz with ⟨w, ⟨hwlen, _⟩, b, hbB, rfl⟩
    obtain ⟨M, hM0, hMn, hbj⟩ := hB_frac b hbB
    obtain ⟨Z, hZ⟩ := digitWordMap_pow_mul_coord hn j w b
    rw [hwlen] at hZ
    refine ⟨fun K hK ↦ ?_, ⟨M + (n : ℤ) * Z, ?_⟩⟩
    · have hfrac : (M : ℝ) / (n : ℝ) = (K : ℝ) - (Z : ℝ) := by linarith
      have hmulZ : (M : ℝ) = ((n : ℤ) * (K - Z) : ℤ) := by
        push_cast
        rw [← hfrac]
        field_simp [hn_pos.ne']
      have hInt : M = (n : ℤ) * (K - Z) := Int.cast_injective hmulZ
      have hcases : K - Z ≤ 0 ∨ 1 ≤ K - Z := by omega
      rcases hcases with hle0 | hge1
      · have : (n : ℤ) * (K - Z) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle0
        omega
      · have : (n : ℤ) ≤ (n : ℤ) * (K - Z) := le_mul_of_one_le_right (by omega) hge1
        omega
    · rw [pow_succ', mul_assoc, hZ, hbj]
      push_cast
      field_simp [hn_pos.ne']
  have hTm_disj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦ T₀^[m] B) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨K, hK⟩ := (hTm_not_int m₁ z hz₁).2
      have hpow : (n : ℝ) ^ m₂ = (n : ℝ) ^ (m₂ - (m₁ + 1)) * (n : ℝ) ^ (m₁ + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hlt]
      have hnot := (hTm_not_int m₂ z hz₂).1 ((n : ℤ) ^ (m₂ - (m₁ + 1)) * K)
      apply hnot
      rw [hpow, mul_assoc, hK]
      push_cast
      ring
    · obtain ⟨K, hK⟩ := (hTm_not_int m₂ z hz₂).2
      have hpow : (n : ℝ) ^ m₁ = (n : ℝ) ^ (m₁ - (m₂ + 1)) * (n : ℝ) ^ (m₂ + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hlt]
      have hnot := (hTm_not_int m₁ z hz₁).1 ((n : ℤ) ^ (m₁ - (m₂ + 1)) * K)
      apply hnot
      rw [hpow, mul_assoc, hK]
      push_cast
      ring
  have hc_pos : 0 < μH[s] B := by
    have hQ_pos : 0 < μH[s] Qα := by
      have hm := (fractalCube_interDigit_hausdorffMeasure_pos_and_lt_top hn hD₁ α hGα_ne).1
      simpa [Qα, Gα, s, hGα] using hm
    have hfac_pos : 0 < ENNReal.ofReal ((n : ℝ)⁻¹) ^ s :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hn_pos)) ENNReal.ofReal_ne_top
    rw [show B = digitSim n d₁ '' Qα from rfl, hausdorffMeasure_digitSim_image hn d₁ hs0 Qα]
    exact ENNReal.mul_pos hfac_pos.ne' hQ_pos.ne'
  have hmul_le : ∀ M : ℕ, (M : ℝ≥0∞) * μH[s] B ≤ μH[s] (interSet n D₁ D₂ 0) := by
    intro M
    calc (M : ℝ≥0∞) * μH[s] B
        = ∑ m ∈ Finset.range M, μH[s] B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ m ∈ Finset.range M, μH[s] (T₀^[m] B) := by
          refine Finset.sum_congr rfl fun m _ ↦ (hTm_meas m).symm
      _ = μH[s] (⋃ m ∈ Finset.range M, T₀^[m] B) := by
          exact (measure_biUnion_finset (fun m₁ _ m₂ _ h ↦ hTm_disj h)
            fun m _ ↦ (hTm_compact m).measurableSet).symm
      _ ≤ μH[s] (interSet n D₁ D₂ 0) := measure_mono (iUnion₂_subset fun m _ ↦ hT_sub m)
  by_contra hlt_top
  have hne_top : μH[s] (interSet n D₁ D₂ 0) ≠ ⊤ := hlt_top
  rcases eq_or_ne (μH[s] B) ⊤ with hc_top | hc_ne_top
  · have h1 := hmul_le 1
    rw [Nat.cast_one, one_mul, hc_top] at h1
    exact hne_top (top_unique h1)
  · obtain ⟨M, hM⟩ := exists_nat_gt ((μH[s] (interSet n D₁ D₂ 0)).toReal / (μH[s] B).toReal)
    have hcr : 0 < (μH[s] B).toReal := ENNReal.toReal_pos hc_pos.ne' hc_ne_top
    have hltR : (μH[s] (interSet n D₁ D₂ 0)).toReal < (M : ℝ) * (μH[s] B).toReal :=
      (div_lt_iff₀ hcr).mp hM
    have h1 := hmul_le M
    have htoReal := ENNReal.toReal_mono hne_top h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal
    linarith

/-! ### Case 2 of Repaired Lemma 11: $p$-th Refinement Reduction -/

private lemma geom_sum_sub_one_nat {n p : ℕ} (hp : 1 ≤ p) :
    ∑ j : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j.1) = (n : ℤ) ^ p - 1 := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, tsub_zero, Nat.add_sub_cancel, Fin.val_succ]
    rcases eq_or_lt_of_le (Nat.zero_le p) with h0 | hp_pos
    · subst h0; simp
    · have hsub : ∀ j : Fin p, p - (j.1 + 1) = p - 1 - j.1 := fun j ↦ by omega
      have hrest : ∑ j : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - (j.1 + 1)) = (n : ℤ) ^ p - 1 := by
        calc ∑ j : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - (j.1 + 1))
            = ∑ j : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j.1) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hsub j]
          _ = (n : ℤ) ^ p - 1 := ih hp_pos
      rw [hrest, pow_succ']
      ring

private lemma refinementWordDigit_coord {k n p : ℕ} (w : Fin p → Fin k → ℤ) (i : Fin k) :
    refinementWordDigit n p w i = ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * w j i := by
  change (∑ j : Fin p, ((n : ℤ) ^ (p - 1 - j.1)) • w j) i = _
  simp [Finset.sum_apply]

private lemma refinementWordDigit_injOn {k n p : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (refinementWordDigit n p)
      {w : Fin p → Fin k → ℤ | ∀ (j : Fin p) (i : Fin k), 0 ≤ w j i ∧ w j i < (n : ℤ)} := by
  induction p with
  | zero =>
    intro w₁ _ w₂ _ _
    ext j
    exact Fin.elim0 j
  | succ p ih =>
    intro w₁ hw₁ w₂ hw₂ heq
    have hw₁' : ∀ (j : Fin p) (i : Fin k), 0 ≤ w₁ j.succ i ∧ w₁ j.succ i < (n : ℤ) :=
      fun j i ↦ hw₁ j.succ i
    have hw₂' : ∀ (j : Fin p) (i : Fin k), 0 ≤ w₂ j.succ i ∧ w₂ j.succ i < (n : ℤ) :=
      fun j i ↦ hw₂ j.succ i
    have h0 : ∀ i : Fin k, w₁ 0 i = w₂ 0 i := by
      intro i
      have hi := congr_fun heq i
      rw [refinementWordDigit_coord, refinementWordDigit_coord, Fin.sum_univ_succ,
        Fin.sum_univ_succ] at hi
      simp only [Fin.val_zero, tsub_zero, Nat.add_sub_cancel, Fin.val_succ] at hi
      have hpow_le : ∀ (w : Fin (p + 1) → Fin k → ℤ),
          (∀ j i, 0 ≤ w j i ∧ w j i < (n : ℤ)) →
          0 ≤ (∑ j : Fin p, (n : ℤ) ^ (p - (j.1 + 1)) * w j.succ i) ∧
          (∑ j : Fin p, (n : ℤ) ^ (p - (j.1 + 1)) * w j.succ i) < (n : ℤ) ^ p := by
        intro w hw
        rcases eq_or_lt_of_le (Nat.zero_le p) with h0 | hp_pos
        · subst h0
          simp
        · constructor
          · exact Finset.sum_nonneg fun j _ ↦
              mul_nonneg (pow_nonneg (by omega) _) (hw j.succ i).1
          · have hterm : ∀ j : Fin p,
                (n : ℤ) ^ (p - (j.1 + 1)) * w j.succ i ≤
                  ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j.1) := by
              intro j
              have hle : w j.succ i ≤ (n : ℤ) - 1 := Int.le_sub_one_of_lt (hw j.succ i).2
              have hexp : p - (j.1 + 1) = p - 1 - j.1 := by omega
              rw [hexp, mul_comm]
              exact mul_le_mul_of_nonneg_right hle (pow_nonneg (by omega) _)
            have hsum_le : ∑ j : Fin p, (n : ℤ) ^ (p - (j.1 + 1)) * w j.succ i ≤
                (n : ℤ) ^ p - 1 := by
              calc ∑ j : Fin p, (n : ℤ) ^ (p - (j.1 + 1)) * w j.succ i
                  ≤ ∑ j : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j.1) :=
                    Finset.sum_le_sum fun j _ ↦ hterm j
                _ = (n : ℤ) ^ p - 1 := geom_sum_sub_one_nat hp_pos
            omega
      have hb₁ := hpow_le w₁ hw₁
      have hb₂ := hpow_le w₂ hw₂
      have hnp : (0 : ℤ) < (n : ℤ) ^ p := pow_pos (by omega) p
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (n : ℤ) ^ p * (w₁ 0 i + 1) ≤ (n : ℤ) ^ p * w₂ 0 i :=
          mul_le_mul_of_nonneg_left (by omega) hnp.le
        linarith
      · have h1 : (n : ℤ) ^ p * (w₂ 0 i + 1) ≤ (n : ℤ) ^ p * w₁ 0 i :=
          mul_le_mul_of_nonneg_left (by omega) hnp.le
        linarith
    have htail : refinementWordDigit n p (fun j ↦ w₁ j.succ) =
        refinementWordDigit n p (fun j ↦ w₂ j.succ) := by
      ext i
      have hi := congr_fun heq i
      rw [refinementWordDigit_coord, refinementWordDigit_coord, Fin.sum_univ_succ,
        Fin.sum_univ_succ] at hi
      simp only [Fin.val_zero, tsub_zero, Nat.add_sub_cancel, Fin.val_succ, h0 i] at hi
      have hcan := add_left_cancel hi
      rw [refinementWordDigit_coord, refinementWordDigit_coord]
      have hcong : ∀ w : Fin (p + 1) → Fin k → ℤ,
          ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * w j.succ i =
          ∑ j : Fin p, (n : ℤ) ^ (p - (j.1 + 1)) * w j.succ i := by
        intro w
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have : p - 1 - j.1 = p - (j.1 + 1) := by omega
        rw [this]
      rw [hcong w₁, hcong w₂, hcan]
    have hsucc := ih hw₁' hw₂' htail
    ext j i
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact h0 i
    · exact congr_fun (congr_fun hsucc j') i

private lemma card_refinementDigitSet {k n p : ℕ} (hn : 1 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D) :
    (refinementDigitSet n p D).card = D.card ^ p := by
  classical
  have hinj : Set.InjOn (refinementWordDigit n p)
      ((Fintype.piFinset fun _ : Fin p ↦ D : Finset (Fin p → Fin k → ℤ)) :
        Set (Fin p → Fin k → ℤ)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hw₁ hw₂
    exact refinementWordDigit_injOn hn
      (fun j i ↦ isDigitSet_iff.mp hD (w₁ j) (hw₁ j) i)
      (fun j i ↦ isDigitSet_iff.mp hD (w₂ j) (hw₂ j) i) heq
  have himg : refinementDigitSet n p D =
      (Fintype.piFinset fun _ : Fin p ↦ D).image (refinementWordDigit n p) := by
    ext d; simp [mem_refinementDigitSet_iff]
  rw [himg, Finset.card_image_of_injOn hinj, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private lemma refinementDigitSet_inter {k n p : ℕ} (hn : 1 ≤ n) {A B : Finset (Fin k → ℤ)}
    (hA : IsDigitSet n A) (hB : IsDigitSet n B) :
    refinementDigitSet n p A ∩ refinementDigitSet n p B = refinementDigitSet n p (A ∩ B) := by
  ext d
  simp only [Finset.mem_inter, mem_refinementDigitSet_iff]
  constructor
  · rintro ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hw₂eq⟩⟩
    have heq : w₁ = w₂ := refinementWordDigit_injOn hn
      (fun j i ↦ isDigitSet_iff.mp hA (w₁ j) (hw₁ j) i)
      (fun j i ↦ isDigitSet_iff.mp hB (w₂ j) (hw₂ j) i) hw₂eq.symm
    subst heq
    exact ⟨w₁, fun j ↦ ⟨hw₁ j, hw₂ j⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, fun j ↦ (hw j).1, rfl⟩, ⟨w, fun j ↦ (hw j).2, rfl⟩⟩

private lemma refinementDigitSet_faceShift_add {k n p : ℕ} (hp : 1 ≤ p)
    (D : Finset (Fin k → ℤ)) (v : Fin k → ℤ) :
    (refinementDigitSet n p D).image (fun d ↦ d + ((n ^ p : ℤ) - 1) • v) =
      refinementDigitSet n p (D.image fun d ↦ d + ((n : ℤ) - 1) • v) := by
  ext d
  simp only [Finset.mem_image, mem_refinementDigitSet_iff]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨fun j ↦ w j + ((n : ℤ) - 1) • v, fun j ↦ ⟨w j, hw j, rfl⟩, ?_⟩
    ext i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, refinementWordDigit_coord,
      refinementWordDigit_coord]
    have hsplit : ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * (w j + ((n : ℤ) - 1) • v) i =
        (∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * w j i) +
        (∑ j : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j.1)) * v i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, geom_sum_sub_one_nat hp]
  · rintro ⟨w', hw', rfl⟩
    choose w hw hweq using hw'
    refine ⟨refinementWordDigit n p w, ⟨w, hw, rfl⟩, ?_⟩
    ext i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, refinementWordDigit_coord,
      refinementWordDigit_coord]
    have hsplit : ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * w' j i =
        (∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * w j i) +
        (∑ j : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j.1)) * v i := by
      calc ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * w' j i
          = ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * (w j i + ((n : ℤ) - 1) * v i) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← (hweq j)]
            simp
        _ = (∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * w j i) +
            (∑ j : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j.1)) * v i := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, geom_sum_sub_one_nat hp]

lemma isDigitSet_faceDigitSet_shift {k n : ℕ} {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D) (α : FaceCode k) :
    IsDigitSet n ((faceDigitSet n (-α) D).image fun d ↦ d + ((n : ℤ) - 1) • α.val) := by
  rw [isDigitSet_iff]
  intro d hd i
  rcases Finset.mem_image.mp hd with ⟨d₂, hd₂, rfl⟩
  have hd₂' := isDigitSet_iff.mp hD d₂ (mem_faceDigitSet_iff.mp hd₂).1 i
  have hd₂f := (mem_faceDigitSet_iff.mp hd₂).2 i
  rcases α.prop i with ha | ha | ha
  · have h1 := hd₂f.1 (by simp [ha]); simp [ha]; omega
  · simp [ha, hd₂']
  · have h1 := hd₂f.2 (by simp [ha]); simp [ha]; omega

private lemma interDigit_refinementDigitSet {k n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k) :
    interDigit (n ^ p) (refinementDigitSet n p D₁) (refinementDigitSet n p D₂) α =
      refinementDigitSet n p (interDigit n D₁ D₂ α) := by
  have hD₁p : IsDigitSet (n ^ p) (refinementDigitSet n p D₁) :=
    isDigitSet_refinementDigitSet hn hp hD₁
  have hD₂p : IsDigitSet (n ^ p) (refinementDigitSet n p D₂) :=
    isDigitSet_refinementDigitSet hn hp hD₂
  rw [← faceDigitSet_inter_eq_interDigit hD₁p hD₂p α,
    faceDigitSet_refinementDigitSet hn hp hD₁ α,
    faceDigitSet_refinementDigitSet hn hp hD₂ (-α),
    show ((↑(n ^ p) : ℤ) - 1) = ((n ^ p : ℤ) - 1) by simp,
    refinementDigitSet_faceShift_add hp,
    refinementDigitSet_inter (by omega : 1 ≤ n)
      (isDigitSet_iff.mpr fun d hd ↦ isDigitSet_iff.mp hD₁ d (mem_faceDigitSet_iff.mp hd).1)
      (isDigitSet_faceDigitSet_shift hD₂ α),
    faceDigitSet_inter_eq_interDigit hD₁ hD₂ α]

private lemma int_sum_telescope : ∀ {p : ℕ} (f : Fin (p + 1) → ℤ),
    ∑ j : Fin p, (f j.succ - f j.castSucc) = f (Fin.last p) - f 0
  | 0, f => by simp
  | p + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := int_sum_telescope (fun j : Fin (p + 1) ↦ f j.castSucc)
    change (∑ j : Fin p, (f j.succ.castSucc - f j.castSucc.castSucc)) +
      (f (Fin.last p).succ - f (Fin.last p).castSucc) = f (Fin.last (p + 1)) - f 0
    rw [ih]
    have h1 : (Fin.last p).castSucc = Fin.castSucc (Fin.last p) := rfl
    have h2 : (Fin.last p).succ = Fin.last (p + 1) := rfl
    have h3 : (0 : Fin (p + 1)).castSucc = 0 := rfl
    rw [h2, h3]
    ring

private lemma chain_telescope_refinement {k n : ℕ} (D₁ D₂ : Finset (Fin k → ℤ)) :
    ∀ {p : ℕ} (_ : 1 ≤ p) (γ : Fin (p + 1) → FaceCode k),
      γ 0 = 0 →
      (∀ j : Fin p, (edgeDigit n D₁ D₂ (γ j.castSucc) (γ j.succ)).Nonempty) →
      (edgeDigit (n ^ p) (refinementDigitSet n p D₁) (refinementDigitSet n p D₂) 0
        (γ (Fin.last p))).Nonempty := by
  intro p _ γ h0 hG
  choose d₁ hd₁ using hG
  let d₂ : Fin p → Fin k → ℤ := fun j ↦ d₁ j - (n : ℤ) • (γ j.castSucc).val + (γ j.succ).val
  have hd₂ : ∀ j : Fin p, d₂ j ∈ D₂ := fun j ↦ (mem_edgeDigit_iff.mp (hd₁ j)).2
  have hd₁' : ∀ j : Fin p, d₁ j ∈ D₁ := fun j ↦ (mem_edgeDigit_iff.mp (hd₁ j)).1
  refine ⟨refinementWordDigit n p d₁, mem_edgeDigit_iff.mpr ⟨?_, ?_⟩⟩
  · exact mem_refinementDigitSet_iff.mpr ⟨d₁, hd₁', rfl⟩
  · have hzero : (n ^ p : ℤ) • (0 : FaceCode k).val = 0 := by ext i; simp
    rw [Nat.cast_pow, hzero, sub_zero]
    refine mem_refinementDigitSet_iff.mpr ⟨d₂, hd₂, ?_⟩
    ext i
    rw [Pi.add_apply, refinementWordDigit_coord, refinementWordDigit_coord]
    have hdiff : ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * d₂ j i -
        ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * d₁ j i = (γ (Fin.last p)).val i := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin p,
          (n : ℤ) ^ (p - 1 - j.1) * d₂ j i - (n : ℤ) ^ (p - 1 - j.1) * d₁ j i =
            (n : ℤ) ^ (p - j.succ.1) * (γ j.succ).val i -
              (n : ℤ) ^ (p - j.castSucc.1) * (γ j.castSucc).val i := by
        intro j
        have hpow : (n : ℤ) ^ (p - 1 - j.1) * (n : ℤ) = (n : ℤ) ^ (p - j.castSucc.1) := by
          rw [mul_comm, ← pow_succ']
          congr 1
          simp [Fin.val_castSucc]
          omega
        have hexp : p - 1 - j.1 = p - j.succ.1 := by
          simp [Fin.val_succ]
          omega
        simp only [d₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        calc (n : ℤ) ^ (p - 1 - j.1) * (d₁ j i - (n : ℤ) * (γ j.castSucc).val i +
                (γ j.succ).val i) - (n : ℤ) ^ (p - 1 - j.1) * d₁ j i
            = (n : ℤ) ^ (p - 1 - j.1) * (γ j.succ).val i -
                ((n : ℤ) ^ (p - 1 - j.1) * (n : ℤ)) * (γ j.castSucc).val i := by ring
          _ = (n : ℤ) ^ (p - j.succ.1) * (γ j.succ).val i -
                (n : ℤ) ^ (p - j.castSucc.1) * (γ j.castSucc).val i := by rw [hpow, hexp]
      have hsum := Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin p))) ↦ hterm j
      rw [hsum, int_sum_telescope (fun j : Fin (p + 1) ↦ (n : ℤ) ^ (p - j.1) * (γ j).val i)]
      simp [h0]
    linarith

/-- Repaired Lemma 11 (zero source case, `230823.tex:636`): if $0 \prec \bm{\alpha}$ and
$\#G_0 = \#G_{\bm{\alpha}} = l \ge 1$, then $\mu_H^{\log_n l}(F_0) = \infty$. -/
theorem interSet_hausdorffMeasure_eq_top_of_zero_reach {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    {α : FaceCode k} (hreach : structReach n D₁ D₂ 0 α) {l : ℕ} (hl : 1 ≤ l)
    (hG0 : (interDigit n D₁ D₂ 0).card = l)
    (hGα : (interDigit n D₁ D₂ α).card = l) :
    μH[Real.log (l : ℝ) / Real.log (n : ℝ)] (interSet n D₁ D₂ 0) = ⊤ := by
  obtain ⟨p, hp, γ, h0, hlast, hstep⟩ := structReach_exists_chain hreach
  have hG : ∀ j : Fin p, (edgeDigit n D₁ D₂ (γ j.castSucc) (γ j.succ)).Nonempty :=
    fun j ↦ (structEdge_iff.mp (hstep j).2).2.1
  obtain ⟨w₁, hw₁⟩ := chain_telescope_refinement D₁ D₂ hp γ h0 hG
  rw [hlast] at hw₁
  have hnp : 2 ≤ n ^ p := by
    calc 2 ≤ n := hn
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ p := Nat.pow_le_pow_right (by omega) hp
  have hD₁p : IsDigitSet (n ^ p) (refinementDigitSet n p D₁) :=
    isDigitSet_refinementDigitSet hn hp hD₁
  have hD₂p : IsDigitSet (n ^ p) (refinementDigitSet n p D₂) :=
    isDigitSet_refinementDigitSet hn hp hD₂
  have hα0 : α ≠ 0 := (structReach_strict_le hreach).2.symm
  have hlp : 1 ≤ l ^ p := Nat.one_le_pow p l hl
  have hG0p : (interDigit (n ^ p) (refinementDigitSet n p D₁)
      (refinementDigitSet n p D₂) 0).card = l ^ p := by
    rw [interDigit_refinementDigitSet hn hp hD₁ hD₂ 0,
      card_refinementDigitSet (by omega : 1 ≤ n) (isDigitSet_interDigit hD₁ 0), hG0]
  have hGαp : (interDigit (n ^ p) (refinementDigitSet n p D₁)
      (refinementDigitSet n p D₂) α).card = l ^ p := by
    rw [interDigit_refinementDigitSet hn hp hD₁ hD₂ α,
      card_refinementDigitSet (by omega : 1 ≤ n) (isDigitSet_interDigit hD₁ α), hGα]
  have hres := lemma11_case1 hnp hD₁p hD₂p hα0 hlp hG0p hGαp hw₁
  have hs_eq : Real.log ((l ^ p : ℕ) : ℝ) / Real.log ((n ^ p : ℕ) : ℝ) =
      Real.log (l : ℝ) / Real.log (n : ℝ) := by
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn_gt).ne'
    push_cast
    rw [Real.log_pow, Real.log_pow]
    field_simp [hp_ne, hlogn]
  have hF0_eq : interSet (n ^ p) (refinementDigitSet n p D₁) (refinementDigitSet n p D₂) 0 =
      interSet n D₁ D₂ 0 := by
    ext x
    simp [mem_interSet_iff, fractalCube_refinement hn hp]
  rwa [hs_eq, hF0_eq] at hres

end

end Papers.arxiv_2410_03388
