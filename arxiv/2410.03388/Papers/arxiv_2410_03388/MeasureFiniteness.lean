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

public import Papers.arxiv_2410_03388.Lemma11ZeroReach

/-!
# General Lemma 11 and Hausdorff Measure Finiteness Criterion (Section 3.3, Part 2b)

This module completes Subsection 3.3 of Tetenov and Drozdov (`arXiv:2410.03388`):
1. Proposition `falfa` graph shift reducing $\bm{\alpha} \prec \bm{\beta}$ to $0 \prec \bm{\gamma}$,
   yielding General Lemma 11 (`interSet_hausdorffMeasure_eq_top_of_reach`) for arbitrary
   $\bm{\alpha} \prec \bm{\beta}$.
2. Theorem `dimthm`, Part 3 (`hausdorffMeasure_interSet_lt_top_iff`): $\mu_H^{s(\bm{\alpha})}
   (F_{\bm{\alpha}}) < \infty$ if and only if no two distinct $\Gamma_\Sigma$-comparable
   vertices in $\Gamma_{\bm{\alpha}}$ both attain $\#G_{\bm{\beta}} = \nu(\bm{\alpha})$.
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_03388

public section

/-! ### Proposition `falfa` Graph Shift and General Lemma 11 -/

private def shiftD1 {k : ℕ} (n : ℕ) (α : FaceCode k) (D₁ : Finset (Fin k → ℤ)) :
    Finset (Fin k → ℤ) :=
  faceDigitSet n α D₁

private def shiftD2 {k : ℕ} (n : ℕ) (α : FaceCode k) (D₂ : Finset (Fin k → ℤ)) :
    Finset (Fin k → ℤ) :=
  (faceDigitSet n (-α) D₂).image fun d ↦ d + ((n : ℤ) - 1) • α.val

private lemma isDigitSet_shiftD1 {k n : ℕ} {D₁ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁)
    (α : FaceCode k) : IsDigitSet n (shiftD1 n α D₁) :=
  isDigitSet_iff.mpr fun d hd ↦ isDigitSet_iff.mp hD₁ d (mem_faceDigitSet_iff.mp hd).1

private lemma isDigitSet_shiftD2 {k n : ℕ} {D₂ : Finset (Fin k → ℤ)} (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k) : IsDigitSet n (shiftD2 n α D₂) :=
  isDigitSet_faceDigitSet_shift hD₂ α

private lemma interSet_shift_eq {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) {α γ : FaceCode k} (h : α.compl γ) :
    interSet n D₁ D₂ (α.addOfCompl h) =
      interSet n (shiftD1 n α D₁) (shiftD2 n α D₂) γ := by
  rw [(interSet_eq_faceFractal_inter hn hD₁ hD₂ α).2 h]
  rw [interSet_eq_inter_faceCube hn (isDigitSet_shiftD1 hD₁ α) (isDigitSet_shiftD2 hD₂ α) γ]
  rw [(fractalCube_inter_faceCube hn (isDigitSet_shiftD1 hD₁ α) γ).1,
    (fractalCube_inter_faceCube hn (isDigitSet_shiftD2 hD₂ α) (-γ)).1]
  rfl

private lemma edgeDigit_shift_eq {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)}
    (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) {α γ₁ γ₂ : FaceCode k}
    (h₁ : α.compl γ₁) (h₂ : α.compl γ₂) :
    edgeDigit n D₁ D₂ (α.addOfCompl h₁) (α.addOfCompl h₂) =
      edgeDigit n (shiftD1 n α D₁) (shiftD2 n α D₂) γ₁ γ₂ := by
  ext d
  simp only [mem_edgeDigit_iff, shiftD1, shiftD2, mem_faceDigitSet_iff, Finset.mem_image]
  constructor
  · rintro ⟨hdD₁, hdD₂⟩
    have hd₁ := isDigitSet_iff.mp hD₁ d hdD₁
    have hd₂ := isDigitSet_iff.mp hD₂ _ hdD₂
    have hα₁ : ∀ i : Fin k, (α.val i = 1 → d i = (n : ℤ) - 1) ∧ (α.val i = -1 → d i = 0) := by
      intro i
      have h1i := hd₁ i
      have h2i := hd₂ i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        FaceCode.addOfCompl_val] at h2i
      constructor
      · intro ha1
        have hg1 : γ₁.val i = 0 := (FaceCode.compl_iff.mp h₁ i).resolve_left (by omega)
        have hg2 : γ₂.val i = 0 := (FaceCode.compl_iff.mp h₂ i).resolve_left (by omega)
        rw [ha1, hg1, hg2] at h2i
        omega
      · intro haM1
        have hg1 : γ₁.val i = 0 := (FaceCode.compl_iff.mp h₁ i).resolve_left (by omega)
        have hg2 : γ₂.val i = 0 := (FaceCode.compl_iff.mp h₂ i).resolve_left (by omega)
        rw [haM1, hg1, hg2] at h2i
        omega
    refine ⟨⟨hdD₁, hα₁⟩, d - (n : ℤ) • (α.addOfCompl h₁).val + (α.addOfCompl h₂).val,
      ⟨hdD₂, fun i ↦ ⟨fun ha1 ↦ ?_, fun haM1 ↦ ?_⟩⟩, ?_⟩
    · have ha' : α.val i = -1 := by have : -α.val i = 1 := ha1; omega
      have hg1 : γ₁.val i = 0 := (FaceCode.compl_iff.mp h₁ i).resolve_left (by omega)
      have hg2 : γ₂.val i = 0 := (FaceCode.compl_iff.mp h₂ i).resolve_left (by omega)
      have hdi : d i = 0 := (hα₁ i).2 ha'
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, FaceCode.addOfCompl_val,
        ha', hg1, hg2]
      rw [hdi]; ring
    · have ha' : α.val i = 1 := by have : -α.val i = -1 := haM1; omega
      have hg1 : γ₁.val i = 0 := (FaceCode.compl_iff.mp h₁ i).resolve_left (by omega)
      have hg2 : γ₂.val i = 0 := (FaceCode.compl_iff.mp h₂ i).resolve_left (by omega)
      have hdi : d i = (n : ℤ) - 1 := (hα₁ i).1 ha'
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, FaceCode.addOfCompl_val,
        ha', hg1, hg2]
      rw [hdi]; ring
    · ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, FaceCode.addOfCompl_val]
      ring
  · rintro ⟨⟨hdD₁, _⟩, d₂, ⟨hd₂, _⟩, heq⟩
    refine ⟨hdD₁, ?_⟩
    have hd₂_eq : d - (n : ℤ) • (α.addOfCompl h₁).val + (α.addOfCompl h₂).val = d₂ := by
      ext i
      have hi := congr_arg (fun δ : Fin k → ℤ ↦ δ i) heq
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        FaceCode.addOfCompl_val] at hi ⊢
      linarith
    rwa [hd₂_eq]

private lemma compl_zero_right {k : ℕ} (α : FaceCode k) : α.compl 0 :=
  FaceCode.compl_iff.mpr fun _ ↦ Or.inr rfl

private lemma structEdge_shift_iff {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) {α γ₁ γ₂ : FaceCode k}
    (h₁ : α.compl γ₁) (h₂ : α.compl γ₂) :
    structEdge n D₁ D₂ (α.addOfCompl h₁) (α.addOfCompl h₂) ↔
      structEdge n (shiftD1 n α D₁) (shiftD2 n α D₂) γ₁ γ₂ := by
  rw [structEdge_iff, structEdge_iff, edgeDigit_shift_eq hD₁ hD₂ h₁ h₂,
    interSet_shift_eq hn hD₁ hD₂ h₂]
  refine and_congr_left fun _ ↦ ?_
  rw [FaceCode.le_iff, FaceCode.le_iff]
  constructor
  · intro h i hgi
    have hai : α.val i = 0 := (FaceCode.compl_iff.mp h₁ i).resolve_right hgi
    have h2 : (α.addOfCompl h₁).val i ≠ 0 := by simp [hai, hgi]
    have hres := h i h2
    simp only [FaceCode.addOfCompl_val, hai, zero_add] at hres
    exact hres
  · intro h i hsum
    rcases FaceCode.compl_iff.mp h₁ i with hai | hgi
    · simp only [FaceCode.addOfCompl_val, hai, zero_add] at hsum ⊢
      exact h i hsum
    · have ha2 : α.val i ≠ 0 := by
        intro ha0
        simp [ha0, hgi] at hsum
      have hg2 : γ₂.val i = 0 := (FaceCode.compl_iff.mp h₂ i).resolve_left ha2
      simp [FaceCode.addOfCompl_val, hgi, hg2]

private lemma structReach_shift_of_reach {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) {α β : FaceCode k}
    (hreach : structReach n D₁ D₂ α β) :
    ∃ (γ : FaceCode k) (h : α.compl γ), β = α.addOfCompl h ∧
      structReach n (shiftD1 n α D₁) (shiftD2 n α D₂) 0 γ := by
  have hstrict := structReach_strict_le hreach
  obtain ⟨γ, hcompl, _, rfl⟩ := FaceCode.exists_addOfCompl_of_strict_le hstrict.1 hstrict.2
  refine ⟨γ, hcompl, rfl, ?_⟩
  rw [structReach_iff] at hreach
  have hgen : ∀ δ : FaceCode k,
      Relation.TransGen (fun u v : FaceCode k ↦ u ≠ v ∧ structEdge n D₁ D₂ u v) α δ →
      ∃ (γ' : FaceCode k) (h' : α.compl γ'), δ = α.addOfCompl h' ∧
        structReach n (shiftD1 n α D₁) (shiftD2 n α D₂) 0 γ' := by
    intro δ hgen
    induction hgen with
    | @single b hab =>
      obtain ⟨γb, hb_compl, _, hbeq⟩ :=
        FaceCode.exists_addOfCompl_of_strict_le (structEdge_iff.mp hab.2).1 hab.1
      have h0 : α = α.addOfCompl (compl_zero_right α) := by
        ext i; simp
      have hb_eq : b = α.addOfCompl hb_compl := hbeq
      have hab' : structEdge n D₁ D₂ (α.addOfCompl (compl_zero_right α))
          (α.addOfCompl hb_compl) := by
        rw [← h0, ← hb_eq]
        exact hab.2
      have hne0 : (0 : FaceCode k) ≠ γb := by
        intro hzero
        apply hab.1
        rw [hb_eq]
        ext i
        simp [← hzero]
      have hedge : structEdge n (shiftD1 n α D₁) (shiftD2 n α D₂) 0 γb :=
        (structEdge_shift_iff hn hD₁ hD₂ (compl_zero_right α) hb_compl).mp hab'
      exact ⟨γb, hb_compl, hb_eq, structReach_single hne0 hedge⟩
    | @tail b c h_ab h_bc ih =>
      obtain ⟨γb, hb_compl, rfl, hreach_b⟩ := ih
      have hle_bc := (structEdge_iff.mp h_bc.2).1
      have hle_ac : α ≤ c := FaceCode.le_trans (structReach_strict_le
        (structReach_iff.mpr h_ab)).1 hle_bc
      have hne_ac : α ≠ c := fun h ↦ by
        subst h
        exact h_bc.1 (FaceCode.le_antisymm (structReach_strict_le
          (structReach_iff.mpr h_ab)).1 hle_bc).symm
      obtain ⟨γc, hc_compl, _, hceq⟩ := FaceCode.exists_addOfCompl_of_strict_le hle_ac hne_ac
      have hne_bc : γb ≠ γc := fun h ↦ by
        apply h_bc.1
        rw [hceq]
        ext i; simp [h]
      have hedge : structEdge n (shiftD1 n α D₁) (shiftD2 n α D₂) γb γc := by
        rw [hceq] at h_bc
        exact (structEdge_shift_iff hn hD₁ hD₂ hb_compl hc_compl).mp h_bc.2
      exact ⟨γc, hc_compl, hceq, structReach_trans hreach_b (structReach_single hne_bc hedge)⟩
  obtain ⟨γ', h', hdeq, hres⟩ := hgen (α.addOfCompl hcompl) hreach
  have hγ_eq : γ' = γ := by
    ext i
    have hi := congr_arg (fun δ : FaceCode k ↦ δ.val i) hdeq
    simp only [FaceCode.addOfCompl_val] at hi
    linarith
  exact hγ_eq ▸ hres

/-- General Lemma 11 (`230823.tex:636`): for any $\bm{\alpha} \prec \bm{\beta}$ in $\Gamma_\Sigma$
with $\#G_{\bm{\alpha}} = \#G_{\bm{\beta}} = l \ge 1$, the measure
$\mu_H^{\log_n l}(F_{\bm{\alpha}})$ is infinite. -/
theorem interSet_hausdorffMeasure_eq_top_of_reach {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    {α β : FaceCode k} (hreach : structReach n D₁ D₂ α β) {l : ℕ} (hl : 1 ≤ l)
    (hGα : (interDigit n D₁ D₂ α).card = l)
    (hGβ : (interDigit n D₁ D₂ β).card = l) :
    μH[Real.log (l : ℝ) / Real.log (n : ℝ)] (interSet n D₁ D₂ α) = ⊤ := by
  obtain ⟨γ, hcompl, rfl, h0γ⟩ := structReach_shift_of_reach hn hD₁ hD₂ hreach
  have hF0_eq : interSet n D₁ D₂ α = interSet n (shiftD1 n α D₁) (shiftD2 n α D₂) 0 := by
    have h0 := interSet_shift_eq hn hD₁ hD₂ (compl_zero_right α)
    rwa [show α.addOfCompl (compl_zero_right α) = α by ext i; simp] at h0
  have hG0_eq : interDigit n D₁ D₂ α =
      interDigit n (shiftD1 n α D₁) (shiftD2 n α D₂) 0 := by
    rw [interDigit_def, interDigit_def]
    have h0 := edgeDigit_shift_eq hD₁ hD₂ (compl_zero_right α) (compl_zero_right α)
    rwa [show α.addOfCompl (compl_zero_right α) = α by ext i; simp] at h0
  have hGγ_eq : interDigit n D₁ D₂ (α.addOfCompl hcompl) =
      interDigit n (shiftD1 n α D₁) (shiftD2 n α D₂) γ := by
    rw [interDigit_def, interDigit_def]
    exact edgeDigit_shift_eq hD₁ hD₂ hcompl hcompl
  rw [hF0_eq]
  refine interSet_hausdorffMeasure_eq_top_of_zero_reach hn (isDigitSet_shiftD1 hD₁ α)
    (isDigitSet_shiftD2 hD₂ α) h0γ hl ?_ ?_
  · rwa [← hG0_eq]
  · rwa [← hGγ_eq]

/-! ### Finiteness Criterion for $\mu_H^{s(\bm{\alpha})}(F_{\bm{\alpha}})$
(Theorem `dimthm`, Part 3) -/

private lemma chain_word_image_interSet_sub {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) :
    ∀ {p : ℕ} (γ : Fin (p + 1) → FaceCode k)
      (_ : ∀ j : Fin p, γ j.castSucc ≤ γ j.succ)
      (g : Fin p → Fin k → ℤ)
      (_ : ∀ j : Fin p, g j ∈ edgeDigit n D₁ D₂ (γ j.castSucc) (γ j.succ)),
      digitWordMap n (List.ofFn g) '' interSet n D₁ D₂ (γ (Fin.last p)) ⊆
        interSet n D₁ D₂ (γ 0)
  | 0, γ, _, _, _ => by simp
  | p + 1, γ, hle, g, hg => by
    let γ' : Fin (p + 1) → FaceCode k := fun j ↦ γ j.succ
    let g' : Fin p → Fin k → ℤ := fun j ↦ g j.succ
    have ih := chain_word_image_interSet_sub hn hD₁ hD₂ γ' (fun j ↦ hle j.succ)
      g' (fun j ↦ hg j.succ)
    rw [List.ofFn_succ, digitWordMap_cons, image_comp]
    have hstep : digitSim n (g 0) '' interSet n D₁ D₂ (γ 1) ⊆ interSet n D₁ D₂ (γ 0) := by
      refine Subset.trans ?_ (structOp_interSet_subset hn hD₁ hD₂ (hle 0))
      rw [structOp_apply]
      have h0c : (γ 0) = γ (0 : Fin (p + 1)).castSucc := rfl
      have h1s : (γ 1) = γ (0 : Fin (p + 1)).succ := rfl
      rw [h0c, h1s]
      exact fun z hz ↦ mem_iUnion₂.mpr ⟨g 0, hg 0, hz⟩
    exact (image_mono ih).trans hstep

private lemma exists_word_interSet_subset_interSet {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    {α β : FaceCode k} (hreach : structReachEq n D₁ D₂ α β) :
    ∃ w : List (Fin k → ℤ),
      digitWordMap n w '' interSet n D₁ D₂ β ⊆ interSet n D₁ D₂ α := by
  rcases structReachEq_iff.mp hreach with rfl | hstrict
  · exact ⟨[], by simp⟩
  · obtain ⟨p, _, γ, h0, hlast, hstep⟩ := structReach_exists_chain hstrict
    choose g hg using fun j : Fin p ↦ (structEdge_iff.mp (hstep j).2).2.1
    refine ⟨List.ofFn g, ?_⟩
    have hsub := chain_word_image_interSet_sub hn hD₁ hD₂ γ
      (fun j ↦ (structEdge_iff.mp (hstep j).2).1) g hg
    rwa [h0, hlast] at hsub

private noncomputable def reachCount' {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ))
    (α : FaceCode k) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun β : FaceCode k ↦ structReach n D₁ D₂ α β).card

private lemma hausdorffMeasure_interSet_lt_top_of_no_comp {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) :
    ∀ (N : ℕ) (α : FaceCode k),
      reachCount' n D₁ D₂ α = N →
      (¬ ∃ β₁ β₂ : FaceCode k,
        structReachEq n D₁ D₂ α β₁ ∧ structReachEq n D₁ D₂ α β₂ ∧
        structReach n D₁ D₂ β₁ β₂ ∧
        (interDigit n D₁ D₂ β₁).card = nuDeg n D₁ D₂ α ∧
        (interDigit n D₁ D₂ β₂).card = nuDeg n D₁ D₂ α) →
      μH[dimExp n D₁ D₂ α] (interSet n D₁ D₂ α) < ⊤ := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro α hN hno
    by_cases hne : (interSet n D₁ D₂ α).Nonempty
    · have hnu_pos : 1 ≤ nuDeg n D₁ D₂ α := one_le_nuDeg_of_nonempty hn hD₁ hD₂ hne
      have hs0 : 0 ≤ dimExp n D₁ D₂ α := dimExp_nonneg hn D₁ D₂ α
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt
      let sNN : ℝ≥0 := ⟨dimExp n D₁ D₂ α, hs0⟩
      have hs_coe : (sNN : ℝ) = dimExp n D₁ D₂ α := rfl
      have hβ_lt_top : ∀ β : FaceCode k, structReach n D₁ D₂ α β →
          μH[dimExp n D₁ D₂ α] (interSet n D₁ D₂ β) < ⊤ := by
        intro β hαβ
        have hnu_le : nuDeg n D₁ D₂ β ≤ nuDeg n D₁ D₂ α := nuDeg_le_of_reach hαβ
        rcases Nat.lt_or_eq_of_le hnu_le with hnu_lt | hnu_eq
        · have hdim_lt : dimH (interSet n D₁ D₂ β) < (sNN : ℝ≥0∞) := by
            rw [interSet_dimH hn hD₁ hD₂ β]
            have hbpos : 0 < nuDeg n D₁ D₂ β :=
              one_le_nuDeg_of_nonempty hn hD₁ hD₂ (structReach_nonempty_end hαβ)
            have hlt_real : dimExp n D₁ D₂ β < (sNN : ℝ) := by
              rw [hs_coe, dimExp_def, dimExp_def]
              exact div_lt_div_of_pos_right
                (Real.log_lt_log (by exact_mod_cast hbpos) (by exact_mod_cast hnu_lt)) hlogn
            rw [ENNReal.ofReal_lt_coe_iff (dimExp_nonneg hn D₁ D₂ β)]
            exact hlt_real
          rw [← hs_coe, hausdorffMeasure_of_dimH_lt hdim_lt]
          exact ENNReal.zero_lt_top
        · let Sα := Finset.univ.filter fun γ : FaceCode k ↦ structReach n D₁ D₂ α γ
          let Sβ := Finset.univ.filter fun γ : FaceCode k ↦ structReach n D₁ D₂ β γ
          have hssub : Sβ ⊂ Sα := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ β, hαβ⟩, fun hmem ↦ ?_⟩
              exact structReach_irrefl β (Finset.mem_filter.mp hmem).2
            · intro γ hγ
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ γ,
                structReach_trans hαβ (Finset.mem_filter.mp hγ).2⟩
          have hcard_lt : reachCount' n D₁ D₂ β < N := by
            have hα_eq : reachCount' n D₁ D₂ α = Sα.card := by unfold reachCount'; rfl
            have hβ_eq : reachCount' n D₁ D₂ β = Sβ.card := by unfold reachCount'; rfl
            rw [hβ_eq, ← hN, hα_eq]
            exact Finset.card_lt_card hssub
          have hno_β : ¬ ∃ γ₁ γ₂ : FaceCode k,
              structReachEq n D₁ D₂ β γ₁ ∧ structReachEq n D₁ D₂ β γ₂ ∧
              structReach n D₁ D₂ γ₁ γ₂ ∧
              (interDigit n D₁ D₂ γ₁).card = nuDeg n D₁ D₂ β ∧
              (interDigit n D₁ D₂ γ₂).card = nuDeg n D₁ D₂ β := by
            rintro ⟨γ₁, γ₂, h1, h2, h12, hc1, hc2⟩
            exact hno ⟨γ₁, γ₂,
              structReachEq_trans (structReachEq_of_reach hαβ) h1,
              structReachEq_trans (structReachEq_of_reach hαβ) h2,
              h12, hc1.trans hnu_eq, hc2.trans hnu_eq⟩
          have him := ih (reachCount' n D₁ D₂ β) hcard_lt β rfl hno_β
          rwa [dimExp_def, hnu_eq, ← dimExp_def] at him
      have hB_lt_top : μH[dimExp n D₁ D₂ α] (interTail n D₁ D₂ α) < ⊤ := by
        rw [interTail_def]
        refine lt_of_le_of_lt (measure_iUnion_le _) ?_
        rw [tsum_eq_sum (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h)]
        refine (ENNReal.sum_lt_top).2 fun β _ ↦ ?_
        by_cases hαβ : structReach n D₁ D₂ α β
        · simp only [hαβ, iUnion_true, structOp_apply, ← digitOp_apply]
          refine lt_of_le_of_lt (hausdorffMeasure_digitOp_le hn _ hs0 _) ?_
          have hpow_lt : ENNReal.ofReal ((n : ℝ)⁻¹) ^ dimExp n D₁ D₂ α < ⊤ := by
            rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hn_pos)]
            exact ENNReal.ofReal_lt_top
          exact ENNReal.mul_lt_top
            (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top
              (n := (edgeDigit n D₁ D₂ α β).card))) hpow_lt)
            (hβ_lt_top β hαβ)
        · simp only [hαβ, iUnion_false, measure_empty, ENNReal.zero_lt_top]
      have hGα_le : (interDigit n D₁ D₂ α).card ≤ nuDeg n D₁ D₂ α :=
        card_interDigit_le_nuDeg (structReachEq_refl (n := n) D₁ D₂ α)
      rw [interSet_eq_fractalCube_union_iUnion_digitOp hn hD₁ hD₂ α]
      refine lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
      · rcases Nat.eq_zero_or_pos (interDigit n D₁ D₂ α).card with h0 | hpos
        · have hDe : interDigit n D₁ D₂ α = ∅ := Finset.card_eq_zero.mp h0
          simp [hDe, fractalCube_empty]
        · rcases Nat.lt_or_eq_of_le hGα_le with hlt | heq
          · have hdim_lt : dimH (fractalCube n (interDigit n D₁ D₂ α)) < (sNN : ℝ≥0∞) := by
              rw [fractalCube_interDigit_dimH hn hD₁ α (Finset.card_pos.mp hpos)]
              have hltR : Real.log ((interDigit n D₁ D₂ α).card : ℝ) / Real.log (n : ℝ) <
                  (sNN : ℝ) := by
                rw [hs_coe, dimExp_def]
                exact div_lt_div_of_pos_right
                  (Real.log_lt_log (by exact_mod_cast hpos) (by exact_mod_cast hlt)) hlogn
              have hnn : 0 ≤ Real.log ((interDigit n D₁ D₂ α).card : ℝ) / Real.log (n : ℝ) :=
                div_nonneg (Real.log_nonneg (by exact_mod_cast hpos)) hlogn.le
              rw [ENNReal.ofReal_lt_coe_iff hnn]
              exact hltR
            rw [← hs_coe, hausdorffMeasure_of_dimH_lt hdim_lt]
            exact ENNReal.zero_lt_top
          · have hm := (fractalCube_interDigit_hausdorffMeasure_pos_and_lt_top hn hD₁ α
              (Finset.card_pos.mp hpos)).2
            rwa [heq, ← dimExp_def] at hm
      · rcases Nat.lt_or_eq_of_le hGα_le with hlt | heq
        · let r : ℝ≥0∞ := ((interDigit n D₁ D₂ α).card : ℝ≥0∞) *
              ENNReal.ofReal ((n : ℝ)⁻¹) ^ dimExp n D₁ D₂ α
          have hr_lt_one : r < 1 := by
            have hinv : ENNReal.ofReal ((n : ℝ)⁻¹) ^ dimExp n D₁ D₂ α =
                ((nuDeg n D₁ D₂ α : ℝ≥0∞))⁻¹ := by
              have h1 := ennreal_card_mul_inv_rpow_eq_one hn hnu_pos
              rw [← dimExp_def] at h1
              calc ENNReal.ofReal ((n : ℝ)⁻¹) ^ dimExp n D₁ D₂ α
                  = ((nuDeg n D₁ D₂ α : ℝ≥0∞)⁻¹ * (nuDeg n D₁ D₂ α : ℝ≥0∞)) *
                      ENNReal.ofReal ((n : ℝ)⁻¹) ^ dimExp n D₁ D₂ α := by
                    rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
                      (ENNReal.natCast_ne_top (n := nuDeg n D₁ D₂ α)), one_mul]
                _ = (nuDeg n D₁ D₂ α : ℝ≥0∞)⁻¹ * ((nuDeg n D₁ D₂ α : ℝ≥0∞) *
                      ENNReal.ofReal ((n : ℝ)⁻¹) ^ dimExp n D₁ D₂ α) := mul_assoc _ _ _
                _ = ((nuDeg n D₁ D₂ α : ℝ≥0∞))⁻¹ := by rw [h1, mul_one]
            rw [show r = ((nuDeg n D₁ D₂ α : ℝ≥0∞))⁻¹ * ((interDigit n D₁ D₂ α).card : ℝ≥0∞)
              from by simp only [r, hinv, mul_comm]]
            rw [← ENNReal.div_eq_inv_mul]
            exact ENNReal.div_lt_of_lt_mul (by
              rw [one_mul]
              exact Nat.cast_lt.mpr hlt)
          calc μH[dimExp n D₁ D₂ α] (⋃ m : ℕ, (digitOp n (interDigit n D₁ D₂ α))^[m]
                  (interTail n D₁ D₂ α))
              ≤ ∑' m : ℕ, μH[dimExp n D₁ D₂ α]
                  ((digitOp n (interDigit n D₁ D₂ α))^[m] (interTail n D₁ D₂ α)) :=
                measure_iUnion_le _
            _ ≤ ∑' m : ℕ, r ^ m * μH[dimExp n D₁ D₂ α] (interTail n D₁ D₂ α) :=
                tsum_le_tsum fun m ↦ hausdorffMeasure_digitOp_iterate_le hn _ hs0 _ m
            _ = (∑' m : ℕ, r ^ m) * μH[dimExp n D₁ D₂ α] (interTail n D₁ D₂ α) :=
                ENNReal.tsum_mul_right
            _ = (1 - r)⁻¹ * μH[dimExp n D₁ D₂ α] (interTail n D₁ D₂ α) := by
                rw [ENNReal.tsum_geometric]
            _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr_lt_one))
                hB_lt_top
        · have hB_zero : μH[dimExp n D₁ D₂ α] (interTail n D₁ D₂ α) = 0 := by
            rcases Nat.lt_or_eq_of_le hnu_pos with hnu_ge2 | hnu_eq1
            · have hB_dim : dimH (interTail n D₁ D₂ α) < (sNN : ℝ≥0∞) := by
                have hs_pos : (0 : ℝ) < (sNN : ℝ) := by
                  rw [hs_coe, dimExp_def]
                  exact div_pos (Real.log_pos (by exact_mod_cast hnu_ge2)) hlogn
                have h0_lt : (0 : ℝ≥0∞) < (sNN : ℝ≥0∞) := ENNReal.coe_pos.mpr hs_pos
                rw [interTail_def, dimH_iUnion]
                let f : FaceCode k → ℝ≥0∞ := fun β ↦ dimH (⋃ (_ : structReach n D₁ D₂ α β),
                  structOp n D₁ D₂ α β (interSet n D₁ D₂ β))
                refine lt_of_le_of_lt
                  (iSup_le fun β : FaceCode k ↦ Finset.le_sup (f := f) (Finset.mem_univ β)) ?_
                rw [Finset.sup_lt_iff h0_lt]
                intro β _
                dsimp only [f]
                by_cases hαβ : structReach n D₁ D₂ α β
                · simp only [hαβ, iUnion_true]
                  refine lt_of_le_of_lt (dimH_structOp_le hn D₁ D₂ α β _) ?_
                  rw [interSet_dimH hn hD₁ hD₂ β]
                  have hnu_lt : nuDeg n D₁ D₂ β < nuDeg n D₁ D₂ α := by
                    refine lt_of_le_of_ne (nuDeg_le_of_reach hαβ) fun heq_nu ↦ ?_
                    obtain ⟨γ, hβγ, hcγ⟩ := exists_reachEq_card_eq_nuDeg n D₁ D₂ β
                    exact hno ⟨α, γ, structReachEq_refl (n := n) D₁ D₂ α,
                      structReachEq_trans (structReachEq_of_reach hαβ) hβγ,
                      structReach_of_reach_of_reachEq hαβ hβγ, heq, hcγ.trans heq_nu⟩
                  have hbpos : 0 < nuDeg n D₁ D₂ β :=
                    one_le_nuDeg_of_nonempty hn hD₁ hD₂ (structReach_nonempty_end hαβ)
                  have hltR : dimExp n D₁ D₂ β < (sNN : ℝ) := by
                    rw [hs_coe, dimExp_def, dimExp_def]
                    exact div_lt_div_of_pos_right
                      (Real.log_lt_log (by exact_mod_cast hbpos) (by exact_mod_cast hnu_lt))
                      hlogn
                  rw [ENNReal.ofReal_lt_coe_iff (dimExp_nonneg hn D₁ D₂ β)]
                  exact hltR
                · simp only [hαβ, iUnion_false, dimH_empty, h0_lt]
              rw [← hs_coe]
              exact hausdorffMeasure_of_dimH_lt hB_dim
            · have hno_reach : ∀ β : FaceCode k, ¬ structReach n D₁ D₂ α β := by
                intro β hαβ
                have h1β := one_le_nuDeg_of_nonempty hn hD₁ hD₂ (structReach_nonempty_end hαβ)
                have hleβ := nuDeg_le_of_reach hαβ
                obtain ⟨γ, hβγ, hcγ⟩ := exists_reachEq_card_eq_nuDeg n D₁ D₂ β
                exact hno ⟨α, γ, structReachEq_refl (n := n) D₁ D₂ α,
                  structReachEq_trans (structReachEq_of_reach hαβ) hβγ,
                  structReach_of_reach_of_reachEq hαβ hβγ, heq, hcγ.trans (by omega)⟩
              have hB_emp : interTail n D₁ D₂ α = ∅ := by
                simp only [interTail_def, hno_reach, iUnion_false, iUnion_empty]
              rw [hB_emp, measure_empty]
          have hTm_zero : ∀ m : ℕ, μH[dimExp n D₁ D₂ α]
              ((digitOp n (interDigit n D₁ D₂ α))^[m] (interTail n D₁ D₂ α)) = 0 := by
            intro m
            exact le_zero_iff.mp ((hausdorffMeasure_digitOp_iterate_le hn _ hs0 _ m).trans
              (by rw [hB_zero, mul_zero]))
          calc μH[dimExp n D₁ D₂ α] (⋃ m : ℕ, (digitOp n (interDigit n D₁ D₂ α))^[m]
                  (interTail n D₁ D₂ α))
              ≤ ∑' m : ℕ, μH[dimExp n D₁ D₂ α]
                  ((digitOp n (interDigit n D₁ D₂ α))^[m] (interTail n D₁ D₂ α)) :=
                measure_iUnion_le _
            _ = 0 := by simp [hTm_zero]
            _ < ⊤ := ENNReal.zero_lt_top
    · have hemp : interSet n D₁ D₂ α = ∅ := not_nonempty_iff_eq_empty.mp hne
      simp [hemp]

/-- Theorem 9 (`dimthm`), Part 3 (`230823.tex:603`): the $s(\bm{\alpha})$-dimensional Hausdorff
measure $\mu_H^{s(\bm{\alpha})}(F_{\bm{\alpha}})$ is finite if and only if the set
$\{\bm{\beta} \succcurlyeq \bm{\alpha} : \#G_{\bm{\beta}} = \nu(\bm{\alpha})\}$ does not
contain distinct $\Gamma_\Sigma$-comparable elements. -/
theorem hausdorffMeasure_interSet_lt_top_iff {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k) :
    μH[dimExp n D₁ D₂ α] (interSet n D₁ D₂ α) < ⊤ ↔
      ¬ ∃ β₁ β₂ : FaceCode k,
        structReachEq n D₁ D₂ α β₁ ∧ structReachEq n D₁ D₂ α β₂ ∧
        structReach n D₁ D₂ β₁ β₂ ∧
        (interDigit n D₁ D₂ β₁).card = nuDeg n D₁ D₂ α ∧
        (interDigit n D₁ D₂ β₂).card = nuDeg n D₁ D₂ α := by
  constructor
  · intro hlt ⟨β₁, β₂, hαβ₁, _, h12, hc1, hc2⟩
    have hβ₁_ne : (interSet n D₁ D₂ β₁).Nonempty := by
      obtain ⟨p, hp, γ, h0, _, hstep⟩ := structReach_exists_chain h12
      let j0 : Fin p := ⟨0, hp⟩
      have hedge := (hstep j0).2
      obtain ⟨g, hg⟩ := (structEdge_iff.mp hedge).2.1
      obtain ⟨y, hy⟩ := (structEdge_iff.mp hedge).2.2
      have hmem : digitSim n g y ∈ structOp n D₁ D₂ (γ j0.castSucc) (γ j0.succ)
          (interSet n D₁ D₂ (γ j0.succ)) := by
        rw [structOp_apply]; exact mem_iUnion₂.mpr ⟨g, hg, y, hy, rfl⟩
      have hsub := structOp_interSet_subset hn hD₁ hD₂ (structEdge_iff.mp hedge).1 hmem
      have hγ0 : j0.castSucc = 0 := rfl
      rw [hγ0, h0] at hsub
      exact ⟨_, hsub⟩
    have hl : 1 ≤ nuDeg n D₁ D₂ α := by
      have h1 := one_le_nuDeg_of_nonempty hn hD₁ hD₂ hβ₁_ne
      exact h1.trans (nuDeg_le_of_reachEq hαβ₁)
    have hinf := interSet_hausdorffMeasure_eq_top_of_reach hn hD₁ hD₂ h12 hl hc1 hc2
    obtain ⟨w, hwsub⟩ := exists_word_interSet_subset_interSet hn hD₁ hD₂ hαβ₁
    have hs0 : 0 ≤ dimExp n D₁ D₂ α := dimExp_nonneg hn D₁ D₂ α
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hfac_ne : ENNReal.ofReal (((n : ℝ)⁻¹) ^ w.length) ^ dimExp n D₁ D₂ α ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr hn_pos) w.length))
        ENNReal.ofReal_ne_top).ne'
    have himg_top : μH[dimExp n D₁ D₂ α] (digitWordMap n w '' interSet n D₁ D₂ β₁) = ⊤ := by
      rw [← dimExp_def] at hinf
      rw [hausdorffMeasure_digitWordMap_image hn w hs0, hinf, ENNReal.mul_top hfac_ne]
    have htop_le : (⊤ : ℝ≥0∞) ≤ μH[dimExp n D₁ D₂ α] (interSet n D₁ D₂ α) := by
      rw [← himg_top]
      exact measure_mono hwsub
    exact hlt.not_ge htop_le
  · exact hausdorffMeasure_interSet_lt_top_of_no_comp hn hD₁ hD₂ _ α rfl

end

end Papers.arxiv_2410_03388
