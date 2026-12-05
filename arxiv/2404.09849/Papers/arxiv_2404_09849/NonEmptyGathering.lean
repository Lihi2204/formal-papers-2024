module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Susana N. Gomes,
   Marie-Therese Wolfram, "Steering opinion dynamics through control of social networks",
   arXiv:2404.09849 (v1), https://arxiv.org/abs/2404.09849. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09849.NonEmptySwitching

/-!
# Sequential Chain Gathering and Edge-Erasure Barriers (`arXiv:2404.09849v1`)

Internal steering primitives, subset differential barriers, and inductive prefix/suffix
chain-gathering lemmas for Theorem 3.1 (`main.tex` lines 309–348) of Andrew Nugent, Susana N.
Gomes, and Marie-Therese Wolfram, *"Steering opinion dynamics through control of social networks"*
(`arXiv:2404.09849v1`), proved under standard Lean axioms.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2404_09849

/-! ### 1. Constant-Control Building Blocks, Concatenation, and Reflection -/

/-- Bundled memory-weight control parameters `(s, ℓ, u^+, u^-, S)` for non-empty network control. -/
structure MCtrl where
  /-- Edge-weight rate function `s : ℝ → ℝ`. -/
  s : ℝ → ℝ
  /-- Edge-weight target function `ℓ : ℝ → ℝ`. -/
  ℓ : ℝ → ℝ
  /-- Edge-creating control value `u^+`. -/
  uP : ℝ
  /-- Edge-removing control value `u^-`. -/
  uM : ℝ
  /-- Edge-erasure speed `S = s(u^-) > 0`. -/
  S : ℝ
  hs0 : s 0 = 0
  hsP : 0 < s uP
  hℓP : ℓ uP ∈ Ioc (0 : ℝ) 1
  hS : 0 < S
  hS_eq : s uM = S
  hℓM : ℓ uM = 0

/-- Guaranteed minimum edge weight `(1 - exp(-s(u^+))) ℓ(u^+)` after unit-time activation
of `u^+`. -/
noncomputable abbrev MCtrl.wP (m : MCtrl) : ℝ := (1 - Real.exp (-m.s m.uP)) * m.ℓ m.uP
lemma MCtrl.wP_pos (m : MCtrl) : 0 < m.wP :=
  mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [m.hsP]))) m.hℓP.1
/-- Predicate that control `u` takes values exclusively in `{0, u^+, u^-}` for all `t ≥ 0`. -/
abbrev MCtrl.CtrlMem {N : ℕ} (m : MCtrl) (u : ℝ → Fin N → Fin N → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ i j : Fin N, u t i j ∈ ({0, m.uP, m.uM} : Set ℝ)
/-- Per-phase displacement error bound `2 N δ₀ / S`. -/
noncomputable abbrev errD (N : ℕ) (δ₀ S : ℝ) : ℝ := 2 * N * δ₀ / S
/-- Predicate that all non-chain off-diagonal weights `w_{ij}` are bounded above by `δ₀`. -/
abbrev OffEdgeLe {N : ℕ} (a b : Fin N) (δ₀ : ℝ) (w : Fin N → Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → ¬ (i.val < a.val ∧ j.val = i.val + 1) →
    ¬ (b.val < i.val ∧ j.val + 1 = i.val) → w i j ≤ δ₀
/-- Predicate that forward chain edges `(j, j + 1)` below `a` have weight at least `m.wP`. -/
abbrev ChainL {N : ℕ} (m : MCtrl) (a : Fin N) (w : Fin N → Fin N → ℝ) : Prop :=
  ∀ j : ℕ, (hj : j < a.val) → m.wP ≤ w ⟨j, by omega⟩ ⟨j + 1, by omega⟩
/-- Predicate that backward chain edges `(i, i - 1)` above `b` have weight at least `m.wP`. -/
abbrev ChainR {N : ℕ} (m : MCtrl) (b : Fin N) (w : Fin N → Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, b.val < i.val → j.val + 1 = i.val → m.wP ≤ w i j

private lemma abs_neg_sub_neg (a b : ℝ) : |-a - -b| = |a - b| := by rw [← abs_neg]; congr 1; ring
private lemma abs_tri3 (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  linarith [abs_sub_le a b d, abs_sub_le b c d]
lemma abs_sub_le_of_Icc {a b L U : ℝ} (ha : a ∈ Icc L U) (hb : b ∈ Icc L U) :
    |a - b| ≤ U - L := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
private lemma memF {N : ℕ} {p : Fin N → Prop} [DecidablePred p] {i : Fin N} (h : p i) :
    i ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
lemma card_fin_sum_le_mul {N : ℕ} (s : Finset (Fin N)) (f : Fin N → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ q ∈ s, f q ≤ b) : ∑ q ∈ s, f q ≤ N * b :=
  (Finset.sum_le_card_nsmul s f b hf).trans <| by
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))) hb
lemma mul_exp_neg_le {a b S t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hS : 0 ≤ S) (ht : 0 ≤ t) :
    a * Real.exp (-S * t) ≤ b :=
  (mul_le_of_le_one_right ha (Real.exp_le_one_iff.mpr (by nlinarith))).trans hab
lemma mem_Icc_of_abs_sub_le {a c η : ℝ} (h : |a - c| ≤ η) : a ∈ Icc (c - η) (c + η) :=
  let ⟨h1, h2⟩ := abs_le.mp h; ⟨by linarith, by linarith⟩
lemma abs_sub_mem_two {N : ℕ} {x : Fin N → ℝ} (hx : IsBoundedOpinion x) (i j : Fin N) :
    |x i - x j| ∈ Icc (0 : ℝ) 2 :=
  have h := isBoundedOpinion_iff.mp hx
  ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(h i).1, (h j).2], by linarith [(h i).2, (h j).1]⟩⟩
lemma exp_neg_log_div {S δ₀ : ℝ} (hS : 0 < S) (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1) :
    0 ≤ -Real.log δ₀ / S ∧ Real.exp (-S * (-Real.log δ₀ / S)) = δ₀ :=
  ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos hδ₀.le hδ₁)) hS.le, by
    rw [show -S * (-Real.log δ₀ / S) = Real.log δ₀ by field_simp [hS.ne']]
    exact Real.exp_log hδ₀⟩
lemma tendsto_mul_exp_neg_shift (B μ τ : ℝ) (hμ : 0 < μ) :
    Tendsto (fun t : ℝ ↦ B * Real.exp (-μ * (t - τ))) atTop (𝓝 0) := by
  simpa [sub_eq_add_neg] using (tendsto_const_nhds (x := B)).mul
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right atTop (-τ) tendsto_id).const_mul_atTop hμ))

section Helpers
variable {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0} {m : MCtrl}

/-- Weight trajectory induced by constant control matrix `u₀` starting from `w₀`. -/
noncomputable def constCtrlW (m : MCtrl) (u₀ w₀ : Fin N → Fin N → ℝ)
    (t : ℝ) (i j : Fin N) : ℝ :=
  if i = j then 1 else constMemoryWeight m.s m.ℓ (u₀ i j) (w₀ i j) 0 t

lemma constCtrl_spec (hφ : IsInteractionFunction φ L_φ)
    {x₀ : Fin N → ℝ} (hx₀ : IsBoundedOpinion x₀)
    {w₀ : Fin N → Fin N → ℝ} (hw₀ : IsNetworkWeight w₀) (u₀ : Fin N → Fin N → ℝ)
    (hu₀ : ∀ i j : Fin N, u₀ i j ∈ ({0, m.uP, m.uM} : Set ℝ)) :
    let w := constCtrlW m u₀ w₀; let x := opinionTrajectory φ w x₀
    IsControlledODESolution φ (memoryControl m.s m.ℓ) (fun _ ↦ u₀) x w ∧ w 0 = w₀ ∧ x 0 = x₀ ∧
    (∀ t : ℝ, ∀ i j : Fin N, u₀ i j = 0 → w t i j = w₀ i j) ∧
    (∀ t : ℝ, ∀ i j : Fin N, i ≠ j → u₀ i j = m.uM → w t i j = w₀ i j * Real.exp (-m.S * t)) ∧
    (∀ t ≥ (1 : ℝ), ∀ i j : Fin N, i ≠ j → u₀ i j = m.uP → m.wP ≤ w t i j) := by
  have hcm i j : Continuous (constMemoryWeight m.s m.ℓ (u₀ i j) (w₀ i j) 0) :=
    continuous_iff_continuousAt.mpr fun r ↦
      (hasDerivAt_constMemoryWeight _ _ _ _ _ r).continuousAt
  refine ⟨isControlledODESolution_opinionTrajectory hφ (memoryControl m.s m.ℓ) hx₀ (fun t ht ↦
    isNetworkWeight_iff.mpr ⟨fun i j ↦ by
      by_cases hij : i = j <;> simp only [constCtrlW, hij, ↓reduceIte]
      · exact ⟨zero_le_one, le_rfl⟩
      · rcases (by simpa using hu₀ i j : u₀ i j = 0 ∨ u₀ i j = m.uP ∨ u₀ i j = m.uM)
          with h | h | h <;> rw [h]
        exacts [constMemoryWeight_zero _ _ _ _ _ m.hs0 ▸ ⟨hw₀.nonneg i j, hw₀.le_one i j⟩,
          constMemoryWeight_mem_Icc m.hsP.le ⟨m.hℓP.1.le, m.hℓP.2⟩
            ⟨hw₀.nonneg i j, hw₀.le_one i j⟩ ht,
          constMemoryWeight_mem_Icc (m.hS_eq ▸ m.hS.le) (m.hℓM.symm ▸ ⟨le_rfl, zero_le_one⟩)
            ⟨hw₀.nonneg i j, hw₀.le_one i j⟩ ht], fun i ↦ by simp [constCtrlW]⟩)
    (fun i j ↦ by by_cases hij : i = j <;> simp only [constCtrlW, hij, ↓reduceIte]; exacts
      [continuousOn_const, (hcm i j).continuousOn]) (fun t _ i j hij ↦ by
      have hc : Continuous fun r ↦
          memoryControl m.s m.ℓ (u₀ i j) (constMemoryWeight m.s m.ℓ (u₀ i j) (w₀ i j) 0 r) := by
        simp only [memoryControl_apply]
        exact continuous_const.mul (continuous_const.sub (hcm i j))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦
        hasDerivAt_constMemoryWeight m.s m.ℓ (u₀ i j) (w₀ i j) 0 r) (hc.intervalIntegrable 0 t)
      simp only [constCtrlW, hij, ↓reduceIte, constMemoryWeight_self] at hftc ⊢
      exact ⟨hc.intervalIntegrable 0 t, by linarith⟩),
    by ext i j; by_cases hij : i = j <;> simp [constCtrlW, hij, hw₀.diag],
    opinionTrajectory_zero _ _ _, fun t i j hu ↦ by
      by_cases hij : i = j <;> simp only [constCtrlW, hij, ↓reduceIte, hw₀.diag]
      rw [hu, constMemoryWeight_zero _ _ _ _ _ m.hs0],
    fun t i j hij hu ↦ by
      simp [constCtrlW, hij, hu, constMemoryWeight_apply, m.hℓM, m.hS_eq],
    fun t ht i j hij hu ↦ by
      simp only [constCtrlW, hij, ↓reduceIte, hu, constMemoryWeight_apply, sub_zero]
      nlinarith [Real.exp_le_exp.mpr (by nlinarith [m.hsP] : -m.s m.uP * t ≤ -m.s m.uP),
        Real.exp_pos (-m.s m.uP * t), m.hℓP.1, hw₀.nonneg i j]⟩

/-- Reachability predicate for steering `(x₀, w₀)` in finite time `T ≥ 0` to a state satisfying
`P` using controls in `{0, u^+, u^-}`. -/
abbrev CanSteer (φ : ℝ → ℝ) (m : MCtrl) (x₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ)
    (P : (Fin N → ℝ) → (Fin N → Fin N → ℝ) → Prop) : Prop :=
  ∃ (T : ℝ) (u w : ℝ → Fin N → Fin N → ℝ), 0 ≤ T ∧ w 0 = w₀ ∧ m.CtrlMem u ∧
    IsControlledODESolution φ (memoryControl m.s m.ℓ) u (opinionTrajectory φ w x₀) w ∧
    P (opinionTrajectory φ w x₀ T) (w T)

lemma canSteer_mono {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ}
    {P Q : (Fin N → ℝ) → (Fin N → Fin N → ℝ) → Prop}
    (h : CanSteer φ m x₀ w₀ P) (hPQ : ∀ x w, P x w → Q x w) : CanSteer φ m x₀ w₀ Q :=
  let ⟨T, u, w, hT, hw0, hu, hsol, hP⟩ := h; ⟨T, u, w, hT, hw0, hu, hsol, hPQ _ _ hP⟩

lemma canSteer_refl (hφ : IsInteractionFunction φ L_φ)
    {x₀ : Fin N → ℝ} (hx₀ : IsBoundedOpinion x₀) {w₀ : Fin N → Fin N → ℝ}
    (hw₀ : IsNetworkWeight w₀) {P : (Fin N → ℝ) → (Fin N → Fin N → ℝ) → Prop} (hP : P x₀ w₀) :
    CanSteer φ m x₀ w₀ P :=
  let ⟨hsol, hw0, hx0, _⟩ := constCtrl_spec hφ hx₀ hw₀ (fun _ _ ↦ 0) (fun _ _ ↦ Or.inl rfl)
  ⟨0, fun _ _ _ ↦ 0, constCtrlW m (fun _ _ ↦ 0) w₀, le_rfl, hw0,
    fun _ _ _ _ ↦ Or.inl rfl, hsol, by rwa [hx0, hw0]⟩

lemma canSteer_trans (hφ : IsInteractionFunction φ L_φ)
    {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ} {P Q : (Fin N → ℝ) → (Fin N → Fin N → ℝ) → Prop}
    (h₁ : CanSteer φ m x₀ w₀ P) (h₂ : ∀ x₁ w₁, P x₁ w₁ → CanSteer φ m x₁ w₁ Q) :
    CanSteer φ m x₀ w₀ Q := by
  obtain ⟨T₁, u₁, w₁, hT₁, hw₁_0, hu₁, hsol₁, hP⟩ := h₁
  obtain ⟨T₂, u₂, w₂, hT₂, hw₂_0, hu₂, hsol₂, hQ⟩ := h₂ _ _ hP
  have hcat := isControlledODESolution_concat hφ hT₁ hsol₁ hsol₂
    (opinionTrajectory_zero _ _ _) hw₂_0
  rw [opinionTrajectory_zero] at hcat
  refine ⟨T₁ + T₂, concatControl T₁ u₁ u₂, concatWeight T₁ w₁ w₂, add_nonneg hT₁ hT₂,
    by rw [concatWeight_of_le hT₁, hw₁_0], fun t ht i j ↦ by
      rw [concatControl_apply]; split_ifs
      exacts [hu₁ t ht i j, hu₂ (t - T₁) (by linarith) i j], hcat.1, ?_⟩
  have hxe := hcat.2.2 (T₁ + T₂) (by linarith); rw [add_sub_cancel_left] at hxe
  rcases eq_or_lt_of_le hT₂ with rfl | hlt
  · rw [add_zero, opinionTrajectory_zero] at hxe; rw [opinionTrajectory_zero] at hQ
    rwa [add_zero, concatWeight_of_le le_rfl, ← hw₂_0, hxe]
  · rwa [concatWeight_of_gt (lt_add_of_pos_right T₁ hlt), add_sub_cancel_left, hxe]

lemma canSteer_finish (hφ : IsInteractionFunction φ L_φ)
    {x_star : ℝ} {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ}
    {P : (Fin N → ℝ) → (Fin N → Fin N → ℝ) → Prop} (h₁ : CanSteer φ m x₀ w₀ P)
    (h₂ : ∀ x_R w_R, P x_R w_R → ∃ (u w : ℝ → Fin N → Fin N → ℝ) (x : ℝ → Fin N → ℝ),
      x 0 = x_R ∧ w 0 = w_R ∧ m.CtrlMem u ∧
      IsControlledODESolution φ (memoryControl m.s m.ℓ) u x w ∧ ReachesConsensusAt x x_star) :
    ∃ (u w : ℝ → Fin N → Fin N → ℝ) (x : ℝ → Fin N → ℝ), x 0 = x₀ ∧ w 0 = w₀ ∧
      m.CtrlMem u ∧ IsControlledODESolution φ (memoryControl m.s m.ℓ) u x w ∧
      ReachesConsensusAt x x_star := by
  obtain ⟨T₁, u₁, w₁, hT₁, hw₁_0, hu₁, hsol₁, hP⟩ := h₁
  obtain ⟨u₂, w₂, x₂, hx₂_0, hw₂_0, hu₂, hsol₂, hcons⟩ := h₂ _ _ hP
  have hcat := isControlledODESolution_concat hφ hT₁ hsol₁ hsol₂ hx₂_0 hw₂_0
  rw [opinionTrajectory_zero] at hcat
  refine ⟨concatControl T₁ u₁ u₂, concatWeight T₁ w₁ w₂,
    opinionTrajectory φ (concatWeight T₁ w₁ w₂) x₀, opinionTrajectory_zero _ _ _,
    by rw [concatWeight_of_le hT₁, hw₁_0], fun t ht i j ↦ by
      rw [concatControl_apply]; split_ifs
      exacts [hu₁ t ht i j, hu₂ (t - T₁) (by linarith) i j],
    hcat.1, reachesConsensusAt_iff.mpr fun i ↦ ?_⟩
  have hEv : (fun t ↦ opinionTrajectory φ (concatWeight T₁ w₁ w₂) x₀ t i) =ᶠ[atTop]
      fun t ↦ x₂ (t + -T₁) i := (eventually_ge_atTop T₁).mono fun t ht ↦ by
    dsimp only; rw [← sub_eq_add_neg]; exact congrFun (hcat.2.2 t ht) i
  exact (((reachesConsensusAt_iff.mp hcons) i).comp
    (tendsto_atTop_add_const_right _ (-T₁) tendsto_id)).congr' hEv.symm

lemma canSteer_with_diam (hφ : IsInteractionFunction φ L_φ)
    {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ} {P : (Fin N → ℝ) → (Fin N → Fin N → ℝ) → Prop}
    (h : CanSteer φ m x₀ w₀ P) :
    CanSteer φ m x₀ w₀ (fun xT wT ↦ P xT wT ∧ vecDiameter xT ≤ vecDiameter x₀) :=
  let ⟨T, u, w, hT, hw0, hu, hsol, hP⟩ := h; ⟨T, u, w, hT, hw0, hu, hsol, hP, by
    simpa [opinionDiameter_apply, opinionTrajectory_zero, vecDiameter_apply] using
      antitoneOn_opinionDiameter hφ hsol le_rfl hT hT⟩

lemma radius_le_rStar {R : ℝ} (hφ : IsSmoothedBoundedConfidence φ L_φ R) :
    R ≤ rStar φ := by
  rcases lt_or_eq_of_le hφ.radius_le_two with hlt | rfl
  · exact (lt_rStar_of_isSmoothedBoundedConfidence hφ hlt).le
  · by_cases hne : (phiRoots φ).Nonempty
    · have hc : IsClosed (phiRoots φ) :=
        (show phiRoots φ = Icc 0 2 ∩ φ ⁻¹' {0} from by ext r; simp [mem_phiRoots_iff]) ▸
          hφ.isInteractionFunction.continuousOn.preimage_isClosed_of_isClosed
            isCompact_Icc.isClosed isClosed_singleton
      have hm := mem_phiRoots_iff.mp (hc.csInf_mem hne ⟨0, fun _ h ↦ (mem_phiRoots_iff.mp h).1.1⟩)
      rw [← rStar_of_nonempty hne] at hm; linarith [hφ.eq_one hm.1, hm.2]
    · rw [rStar_of_not_nonempty hne]

/-- Sign-reversed and index-reversed opinion vector `i ↦ -x(rev i)`. -/
def revNeg (x : Fin N → ℝ) (i : Fin N) : ℝ := -x (Fin.rev i)
@[simp] theorem revNeg_apply (x : Fin N → ℝ) (i : Fin N) : revNeg x i = -x (Fin.rev i) := by rfl
/-- Index-reversed matrix `(i, j) ↦ A(rev i, rev j)`. -/
def revMat (A : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ := A (Fin.rev i) (Fin.rev j)
@[simp] theorem revMat_apply (A : Fin N → Fin N → ℝ) (i j : Fin N) :
    revMat A i j = A (Fin.rev i) (Fin.rev j) := by rfl
lemma revNeg_revNeg (x : Fin N → ℝ) : revNeg (revNeg x) = x := by ext i; simp [revNeg]
lemma revMat_revMat (A : Fin N → Fin N → ℝ) : revMat (revMat A) = A := by
  ext i j; simp [revMat]
lemma isBoundedOpinion_revNeg {x : Fin N → ℝ} :
    IsBoundedOpinion (revNeg x) ↔ IsBoundedOpinion x := by
  simp only [isBoundedOpinion_iff, mem_Icc, revNeg]
  exact ⟨fun h i ↦ by have := h i.rev; rw [Fin.rev_rev] at this; exact ⟨by linarith, by linarith⟩,
    fun h i ↦ ⟨by linarith [(h i.rev).2], by linarith [(h i.rev).1]⟩⟩
lemma isNetworkWeight_revMat {w : Fin N → Fin N → ℝ} :
    IsNetworkWeight (revMat w) ↔ IsNetworkWeight w := by
  simp only [isNetworkWeight_iff, revMat]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ by simpa using h1 i.rev j.rev,
      fun i ↦ by simpa using h2 i.rev⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1 _ _, fun i ↦ h2 _⟩⟩
lemma vecDiameter_revNeg (x : Fin N → ℝ) : vecDiameter (revNeg x) = vecDiameter x := by
  by_cases hne : (Finset.univ : Finset (Fin N)).Nonempty
  · obtain ⟨i₀, _⟩ := hne; have : NeZero N := ⟨(Fin.pos i₀).ne'⟩
    have hM : vecMax (revNeg x) = -vecMin x := le_antisymm
      (vecMax_le_iff.mpr fun i ↦ neg_le_neg (vecMin_le x i.rev)) (neg_le.mp (le_vecMin_iff.mpr
        fun i ↦ neg_le.mp (by simpa [revNeg] using le_vecMax (revNeg x) i.rev)))
    have hm : vecMin (revNeg x) = -vecMax x := le_antisymm (le_neg.mp (vecMax_le_iff.mpr fun i ↦
      le_neg.mpr (by simpa [revNeg] using vecMin_le (revNeg x) i.rev)))
      (le_vecMin_iff.mpr fun i ↦ neg_le_neg (le_vecMax x i.rev))
    rw [vecDiameter_apply, vecDiameter_apply, hM, hm]; ring
  · simp [vecDiameter_apply, vecMax_of_not_nonempty hne, vecMin_of_not_nonempty hne]
lemma opinionDrift_revNeg (φ : ℝ → ℝ) (w : Fin N → Fin N → ℝ)
    (x : Fin N → ℝ) (i : Fin N) :
    opinionDrift φ (revMat w) (revNeg x) i = -opinionDrift φ w x (Fin.rev i) := by
  have hind : inDegree (revMat w) i = inDegree w (Fin.rev i) := by
    simpa [inDegree_apply, revMat] using Fintype.sum_equiv (Fin.revPerm (n := N)) _ _ fun _ ↦ rfl
  have hsum : (∑ j : Fin N, w i.rev j.rev * φ |-x j.rev - -x i.rev| * (-x j.rev - -x i.rev)) =
      -∑ j : Fin N, w i.rev j * φ |x j - x i.rev| * (x j - x i.rev) := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (Fin.revPerm (n := N)) _ _ fun j ↦ by
      simp only [Fin.revPerm_apply, abs_neg_sub_neg]; ring
  simp only [opinionDrift_apply, hind, revMat, revNeg, hsum]; ring
lemma canSteer_revNeg (hφ : IsInteractionFunction φ L_φ)
    {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ} {P : (Fin N → ℝ) → (Fin N → Fin N → ℝ) → Prop}
    (h : CanSteer φ m (revNeg x₀) (revMat w₀) P) :
    CanSteer φ m x₀ w₀ (fun x w ↦ P (revNeg x) (revMat w)) := by
  obtain ⟨T, u_p, w_p, hT, hw_p0, hu_p, hsol_p, hP⟩ := h
  have hsol_r : IsControlledODESolution φ (memoryControl m.s m.ℓ) (fun t ↦ revMat (u_p t))
      (fun t ↦ revNeg (opinionTrajectory φ w_p (revNeg x₀) t)) (fun t ↦ revMat (w_p t)) :=
    ⟨fun t ht ↦ isBoundedOpinion_revNeg.mpr (hsol_p.valid_x t ht),
     fun t ht ↦ isNetworkWeight_revMat.mpr (hsol_p.valid_w t ht),
     fun i ↦ (hsol_p.cont_x i.rev).neg, fun i j ↦ hsol_p.cont_w i.rev j.rev,
     fun t ht i ↦ by rw [opinionDrift_revNeg]; exact (hsol_p.deriv_x t ht i.rev).neg,
     fun t ht i j hij ↦ hsol_p.weight_int t ht i.rev j.rev (Fin.rev_injective.ne hij)⟩
  have hx₀ := isBoundedOpinion_revNeg.mp
    (by simpa [opinionTrajectory_zero] using hsol_p.valid_x 0 le_rfl)
  refine ⟨T, fun t ↦ revMat (u_p t), fun t ↦ revMat (w_p t), hT, by simp [hw_p0, revMat_revMat],
    fun t ht i j ↦ hu_p t ht i.rev j.rev, isControlledODESolution_opinionTrajectory hφ _ hx₀
      hsol_r.valid_w hsol_r.cont_w hsol_r.weight_int, ?_⟩
  have hEq : opinionTrajectory φ (fun t ↦ revMat (w_p t)) x₀ T =
      revNeg (opinionTrajectory φ w_p (revNeg x₀) T) := by
    simpa [revNeg_revNeg, revMat_revMat] using
      (eq_opinionTrajectory_of_isControlledODESolution hφ hsol_r hT).symm
  dsimp only; rwa [hEq, revNeg_revNeg, revMat_revMat]
lemma chainL_rev (b : Fin N) {w : Fin N → Fin N → ℝ} :
    ChainL m (Fin.rev b) (revMat w) ↔ ChainR m b w := by
  refine ⟨fun h i j hbi hji ↦ ?_, fun h j hj ↦ ?_⟩
  · have h1 := h (Fin.rev i).val (by simp only [Fin.val_rev]; omega)
    have hhj : (⟨(Fin.rev i).val + 1, by rw [Fin.val_rev]; omega⟩ : Fin N) = Fin.rev j :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    dsimp only [revMat] at h1; rwa [Fin.eta, hhj, Fin.rev_rev, Fin.rev_rev] at h1
  · simp only [Fin.val_rev] at hj; have := b.isLt
    simpa [revMat] using h (Fin.rev ⟨j, by omega⟩) (Fin.rev ⟨j + 1, by omega⟩)
      (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)
lemma offEdgeLe_rev (a b : Fin N) {δ₀ : ℝ} {w : Fin N → Fin N → ℝ} :
    OffEdgeLe (Fin.rev b) (Fin.rev a) δ₀ (revMat w) ↔ OffEdgeLe a b δ₀ w := by
  have aux (x y : Fin N) {u v : Fin N → Fin N → ℝ} (h : OffEdgeLe x y δ₀ u)
      (hrev : ∀ p q, u (Fin.rev p) (Fin.rev q) = v p q) :
      OffEdgeLe (Fin.rev y) (Fin.rev x) δ₀ v := fun i j hij h1 h2 ↦ by
    rw [← hrev i j]; refine h i.rev j.rev (Fin.rev_injective.ne hij) ?_ ?_
    · rintro ⟨ha, hb⟩; apply h2; have := i.isLt; have := j.isLt; have := x.isLt
      simp only [Fin.val_rev] at ha hb ⊢; exact ⟨by omega, by omega⟩
    · rintro ⟨ha, hb⟩; apply h1; have := i.isLt; have := j.isLt; have := y.isLt
      simp only [Fin.val_rev] at ha hb ⊢; exact ⟨by omega, by omega⟩
  exact ⟨fun h ↦ by simpa [Fin.rev_rev, revMat] using aux _ _ h (fun _ _ ↦ rfl),
    fun h ↦ aux _ _ h (fun _ _ ↦ rfl)⟩

/-! ### 2. Subset Barriers, Row Displacement, and Erase-Step Helpers -/

lemma abs_term_le_two_mul (hφ : IsInteractionFunction φ L_φ)
    {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w) {x : Fin N → ℝ} (hx : IsBoundedOpinion x)
    {i q : Fin N} {b : ℝ} (hb : 0 ≤ b) (hwq : w i q ≤ b) :
    |w i q * φ |x q - x i| * (x q - x i)| ≤ 2 * b := by
  have hd := abs_sub_mem_two hx q i
  rw [abs_mul, abs_mul, abs_of_nonneg (hw.nonneg i q), abs_of_nonneg (hφ.nonneg hd)]
  exact (mul_le_mul ((mul_le_of_le_one_right (hw.nonneg i q) (hφ.le_one hd)).trans hwq)
    hd.2 (abs_nonneg _) hb).trans_eq (by ring)

lemma diam_deg_div_le {x : Fin N → ℝ} (hx : IsBoundedOpinion x)
    {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w) (p : Fin N) {S δ₀ : ℝ}
    (hS : 0 < S) (hδ₀ : 0 ≤ δ₀) (hp : ∀ q : Fin N, q ≠ p → w p q ≤ δ₀) :
    vecDiameter x * (inDegree w p - 1) / S ≤ errD N δ₀ S := by
  have hsum : inDegree w p - 1 ≤ N * δ₀ := by
    rw [← hw.sum_erase_eq_inDegree_sub_one p]
    exact card_fin_sum_le_mul _ _ hδ₀ fun q hq ↦ hp q (Finset.ne_of_mem_erase hq)
  exact (div_le_div_of_nonneg_right (mul_le_mul (vecDiameter_le_two_of_isBoundedOpinion hx) hsum
    (sub_nonneg.mpr (hw.one_le_inDegree p)) zero_le_two) hS.le).trans_eq (by ring)

lemma drift_ge_of_edge (hφ : IsInteractionFunction φ L_φ)
    {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w) {x : Fin N → ℝ} (hx : IsBoundedOpinion x)
    {a t : Fin N} (hat : a ≠ t) {w_min c₀ gap δ : ℝ} (hc₀ : 0 ≤ c₀) (hgap : 0 ≤ gap)
    (hδ : 0 ≤ δ) (hw_at : w_min ≤ w a t) (hφ_at : c₀ ≤ φ |x t - x a|)
    (hxgap : gap ≤ x t - x a) (hrem : ∀ q : Fin N, q ≠ a → q ≠ t → w a q ≤ δ) :
    w_min * c₀ * gap / N - 2 * N * δ ≤ opinionDrift φ w x a := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos a)
  have hmain : w_min * c₀ * gap ≤ w a t * φ |x t - x a| * (x t - x a) := mul_le_mul
    (mul_le_mul hw_at hφ_at hc₀ (hw.nonneg a t)) hxgap hgap
    (mul_nonneg (hw.nonneg a t) (hc₀.trans hφ_at))
  have hrem_bd : |∑ q ∈ (Finset.univ.erase a).erase t,
      w a q * φ |x q - x a| * (x q - x a)| ≤ 2 * N * δ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (card_fin_sum_le_mul _ _ (by positivity) fun q hq ↦
      abs_term_le_two_mul hφ hw hx hδ (hrem q (Finset.ne_of_mem_erase (Finset.mem_erase.mp hq).2)
        (Finset.ne_of_mem_erase hq))).trans_eq (by ring)
  rw [opinionDrift_eq_sum_erase, ← Finset.add_sum_erase _ _
    (Finset.mem_erase.mpr ⟨hat.symm, Finset.mem_univ t⟩), mul_add]
  have h1 : w_min * c₀ * gap / N ≤ (1 / inDegree w a) * (w a t * φ |x t - x a| * (x t - x a)) :=
    by rw [one_div_mul_eq_div]
       exact (div_le_div_of_nonneg_right hmain hN_pos.le).trans (div_le_div_of_nonneg_left
         (mul_nonneg (mul_nonneg (hw.nonneg a t) (hc₀.trans hφ_at)) (hgap.trans hxgap))
         (hw.inDegree_pos a) (hw.inDegree_le_card a))
  have h2 : -(2 * N * δ) ≤ (1 / inDegree w a) *
      ∑ q ∈ (Finset.univ.erase a).erase t, w a q * φ |x q - x a| * (x q - x a) :=
    (abs_le.mp (by rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr (hw.inDegree_pos a).le)]
                   exact (mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀
                     (hw.one_le_inDegree a) (hw.inDegree_pos a).le)).trans hrem_bd)).1
  linarith

lemma subset_upper_at (hφ : IsInteractionFunction φ L_φ)
    {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hsol : IsControlledODESolution φ f u x w) (S_sub : Finset (Fin N))
    {S δ₀ U T : ℝ} (hS : 0 < S) (hδ₀ : 0 < δ₀) (hT : 0 ≤ T) (hinit : ∀ i ∈ S_sub, x 0 i ≤ U)
    (hguard : ∀ t ∈ Ioc 0 T, ∀ i ∈ S_sub,
      x t i ≤ U ∨ ∀ q ∉ S_sub, w t i q ≤ δ₀ * Real.exp (-S * t) ∨ x t q ≤ U) :
    ∀ i ∈ S_sub, x T i ≤ U + errD N δ₀ S := by
  let E : ℝ → ℝ := fun r ↦ errD N δ₀ S * (1 - Real.exp (-S * r))
  have hbar := finite_barrier_le_zero (ι := {k : Fin N // k ∈ S_sub}) (δ := 1) zero_lt_one
    (g := fun k r ↦ x r k.1 - (U + E r)) (t₁ := 0) (T := T)
    (fun k ↦ ((hsol.cont_x k.1).mono Icc_subset_Ici_self).sub
      (continuousOn_const.add (Continuous.continuousOn (by fun_prop))))
    (fun k ↦ by simpa [E] using sub_nonpos.mpr (hinit k.1 k.2)) (fun τ hτ k hk_nn hmax _ ↦ by
      have hτ0 := hτ.1.le; have hwt := hsol.valid_w τ hτ0; have hxt := hsol.valid_x τ hτ0
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos k.1)
      have hU_lt : U < x τ k.1 := by
        have : 0 < E τ := mul_pos (by positivity)
          (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hτ.1])))
        dsimp only [E] at hk_nn; linarith
      have hg := (hguard τ hτ k.1 k.2).resolve_left (not_le.mpr hU_lt)
      have hsum : ∑ q : Fin N, w τ k.1 q * φ |x τ q - x τ k.1| * (x τ q - x τ k.1) ≤
          2 * N * δ₀ * Real.exp (-S * τ) :=
        (card_fin_sum_le_mul _ _ (b := 2 * δ₀ * Real.exp (-S * τ)) (by positivity) fun q _ ↦ by
          by_cases hxq : x τ q ≤ x τ k.1
          · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hwt.nonneg k.1 q)
              (hφ.nonneg (abs_sub_mem_two hxt q k.1))) (sub_nonpos.mpr hxq)).trans (by positivity)
          · exact (le_abs_self _).trans ((abs_term_le_two_mul hφ hwt hxt (by positivity)
              ((hg q fun hq ↦ hxq (by linarith [hmax ⟨q, hq⟩])).resolve_right
                fun hqU ↦ hxq (hqU.trans hU_lt.le))).trans_eq (by ring))).trans_eq (by ring)
      have hdrift : opinionDrift φ (w τ) (x τ) k.1 ≤ 2 * N * δ₀ * Real.exp (-S * τ) := by
        rw [opinionDrift_apply]
        rcases le_or_gt 0 (∑ q : Fin N, w τ k.1 q * φ |x τ q - x τ k.1| * (x τ q - x τ k.1))
          with hs | hs
        exacts [(mul_le_of_le_one_left hs (div_le_one_of_le₀ (hwt.one_le_inDegree k.1)
            (hwt.inDegree_pos k.1).le)).trans hsum,
          (mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (hwt.inDegree_pos k.1).le)
            hs.le).trans (by positivity)]
      have hderiv : HasDerivAt (fun r ↦ U + E r) (2 * N * δ₀ * Real.exp (-S * τ)) τ :=
        ((((show HasDerivAt (fun r ↦ -S * r) (-S) τ by
            simpa using (hasDerivAt_id τ).const_mul (-S)).exp.const_sub 1).const_mul
          (errD N δ₀ S)).const_add U).congr_deriv (by field_simp [hS.ne'])
      exact ⟨_, by linarith, ((hsol.deriv_x τ hτ0 k.1).mono Icc_subset_Ici_self).sub
        hderiv.hasDerivWithinAt⟩)
  intro i hi; have hsub := hbar T ⟨hT, le_rfl⟩ ⟨i, hi⟩
  have h2 := mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-S * T)] :
    1 - Real.exp (-S * T) ≤ 1) (by positivity : 0 ≤ errD N δ₀ S)
  dsimp [E] at hsub; linarith

lemma subset_lower_at (hφ : IsInteractionFunction φ L_φ)
    {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hsol : IsControlledODESolution φ f u x w) (S_sub : Finset (Fin N))
    {S δ₀ L T : ℝ} (hS : 0 < S) (hδ₀ : 0 < δ₀) (hT : 0 ≤ T) (hinit : ∀ i ∈ S_sub, L ≤ x 0 i)
    (hguard : ∀ t ∈ Ioc 0 T, ∀ i ∈ S_sub,
      L ≤ x t i ∨ ∀ q ∉ S_sub, w t i q ≤ δ₀ * Real.exp (-S * t) ∨ L ≤ x t q) :
    ∀ i ∈ S_sub, L - errD N δ₀ S ≤ x T i := fun i hi ↦ by
  have hsol_neg : IsControlledODESolution φ f u (fun t j ↦ -x t j) w :=
    ⟨fun t ht ↦ isBoundedOpinion_iff.mpr fun j ↦
        ⟨by linarith [(isBoundedOpinion_iff.mp (hsol.valid_x t ht) j).2],
         by linarith [(isBoundedOpinion_iff.mp (hsol.valid_x t ht) j).1]⟩,
     hsol.valid_w, fun j ↦ (hsol.cont_x j).neg, hsol.cont_w, fun t ht j ↦ by
        have hd : opinionDrift φ (w t) (fun j ↦ -x t j) j = -opinionDrift φ (w t) (x t) j := by
          simp only [opinionDrift_apply, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
          exact Finset.sum_congr rfl fun q _ ↦ by rw [abs_neg_sub_neg]; ring
        rw [hd]; exact (hsol.deriv_x t ht j).neg, hsol.weight_int⟩
  have hup := subset_upper_at hφ hsol_neg S_sub (U := -L) hS hδ₀ hT
    (fun j hj ↦ neg_le_neg (hinit j hj)) (fun t ht j hj ↦ (hguard t ht j hj).elim
      (fun h ↦ Or.inl (neg_le_neg h)) fun h ↦ Or.inr fun q hq ↦ (h q hq).elim Or.inl
      fun hqL ↦ Or.inr (neg_le_neg hqL)) i hi
  linarith

lemma subset_Icc_at (hφ : IsInteractionFunction φ L_φ)
    {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hsol : IsControlledODESolution φ f u x w) (S_sub : Finset (Fin N))
    {S δ₀ L U T : ℝ} (hS : 0 < S) (hδ₀ : 0 < δ₀) (hT : 0 ≤ T)
    (hinit : ∀ i ∈ S_sub, x 0 i ∈ Icc L U)
    (hcut : ∀ t ∈ Ioc 0 T, ∀ i ∈ S_sub, ∀ q ∉ S_sub, w t i q ≤ δ₀ * Real.exp (-S * t)) :
    ∀ i ∈ S_sub, x T i ∈ Icc (L - errD N δ₀ S) (U + errD N δ₀ S) := fun i hi ↦
  ⟨subset_lower_at hφ hsol S_sub hS hδ₀ hT (fun j hj ↦ (hinit j hj).1)
      (fun t ht j hj ↦ Or.inr fun q hq ↦ Or.inl (hcut t ht j hj q hq)) i hi,
    subset_upper_at hφ hsol S_sub hS hδ₀ hT (fun j hj ↦ (hinit j hj).2)
      (fun t ht j hj ↦ Or.inr fun q hq ↦ Or.inl (hcut t ht j hj q hq)) i hi⟩

lemma erase_row_disp (hφ : IsInteractionFunction φ L_φ)
    {w₀ : Fin N → Fin N → ℝ} (hw₀ : IsNetworkWeight w₀)
    {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hsol : IsControlledODESolution φ (memoryControl m.s m.ℓ) u x w) (hw_init : w 0 = w₀)
    {i : Fin N} {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (hw_row : ∀ q : Fin N, q ≠ i → w₀ i q ≤ δ₀)
    (hu_row : ∀ r ≥ (0 : ℝ), ∀ q : Fin N, q ≠ i → u r i q = m.uM) :
    ∀ t ≥ 0, |x t i - x 0 i| ≤ errD N δ₀ m.S := fun t ht ↦
  (abs_sub_le_of_erase_control hφ hsol le_rfl i m.hS m.hS_eq m.hℓM hu_row ht).trans <| by
    rw [opinionDiameter_apply, ← vecDiameter_apply, hw_init]
    exact diam_deg_div_le (hsol.valid_x 0 le_rfl) hw₀ i m.hS hδ₀ hw_row

lemma erase_freeze_step (hφ : IsInteractionFunction φ L_φ)
    {x₀ : Fin N → ℝ} (hx₀ : IsBoundedOpinion x₀) {w₀ : Fin N → Fin N → ℝ}
    (hw₀ : IsNetworkWeight w₀) (frozen : Fin N → Fin N → Prop) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1) :
    ∃ x₁ w₁, CanSteer φ m x₀ w₀ (fun x' w' ↦ x' = x₁ ∧ w' = w₁) ∧
      IsBoundedOpinion x₁ ∧ IsNetworkWeight w₁ ∧ vecDiameter x₁ ≤ vecDiameter x₀ ∧
      (∀ i j : Fin N, frozen i j → w₁ i j = w₀ i j) ∧
      (∀ i j : Fin N, i ≠ j → ¬ frozen i j → w₁ i j ≤ δ₀) ∧
      (∀ i : Fin N, (∀ q : Fin N, ¬ frozen i q) →
        |x₁ i - x₀ i| ≤ vecDiameter x₀ * (inDegree w₀ i - 1) / m.S) ∧
      (∀ i : Fin N, (∀ q : Fin N, ¬ frozen i q) → (∀ q : Fin N, q ≠ i → w₀ i q ≤ δ₀) →
        |x₁ i - x₀ i| ≤ errD N δ₀ m.S) ∧
      (∀ (S_sub : Finset (Fin N)) (L U : ℝ),
        (∀ i ∈ S_sub, ∀ q ∉ S_sub, ¬ frozen i q ∧ w₀ i q ≤ δ₀) →
        (∀ i ∈ S_sub, x₀ i ∈ Icc L U) →
        ∀ i ∈ S_sub, x₁ i ∈ Icc (L - errD N δ₀ m.S) (U + errD N δ₀ m.S)) := by
  classical
  let u₀ : Fin N → Fin N → ℝ := fun i j ↦ if frozen i j then 0 else m.uM
  have hu₀ i j : u₀ i j ∈ ({0, m.uP, m.uM} : Set ℝ) := by dsimp [u₀]; split_ifs <;> simp
  obtain ⟨hsol, hw0, hx0, hw_zero, hw_minus, _⟩ := constCtrl_spec hφ hx₀ hw₀ u₀ hu₀
  let T₀ := -Real.log δ₀ / m.S; obtain ⟨hT₀, hexp₀⟩ := exp_neg_log_div m.hS hδ₀ hδ₀_le
  refine ⟨_, _, ⟨T₀, fun _ ↦ u₀, constCtrlW m u₀ w₀, hT₀, hw0, fun _ _ i j ↦ hu₀ i j,
      hsol, rfl, rfl⟩, hsol.valid_x T₀ hT₀, hsol.valid_w T₀ hT₀,
    by simpa [opinionDiameter_apply, hx0, vecDiameter_apply] using
      antitoneOn_opinionDiameter hφ hsol le_rfl hT₀ hT₀,
    fun i j hf ↦ hw_zero T₀ i j (ite_eq_left_iff.mpr fun h ↦ absurd hf h),
    fun i j hij hnf ↦ by
      rw [hw_minus T₀ i j hij (ite_eq_right_iff.mpr fun h ↦ absurd h hnf), hexp₀]
      exact mul_le_of_le_one_left hδ₀.le (hw₀.le_one i j),
    fun i hnf ↦ by
      have hr := abs_sub_le_of_erase_control hφ hsol le_rfl i m.hS m.hS_eq m.hℓM
        (fun _ _ q _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnf q)) hT₀
      rwa [opinionDiameter_apply, hx0, hw0, ← vecDiameter_apply] at hr,
    fun i hnf hw_row ↦ by
      have hr := erase_row_disp hφ hw₀ hsol hw0 hδ₀.le hw_row
        (fun _ _ q _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnf q)) T₀ hT₀
      rwa [hx0] at hr,
    fun S_sub L U hcut hinit i hi ↦ subset_Icc_at hφ hsol S_sub m.hS hδ₀ hT₀
      (fun j hj ↦ by rw [hx0]; exact hinit j hj) (fun r _ j hj q hq ↦ by
        rw [hw_minus r j q (fun h ↦ hq (h ▸ hj))
          (ite_eq_right_iff.mpr fun h ↦ absurd h (hcut j hj q hq).1)]
        exact mul_le_mul_of_nonneg_right (hcut j hj q hq).2 (Real.exp_pos _).le) i hi⟩

/-! ### 3. Sequential Chain Tracking and Gathering on Non-Empty Networks -/

lemma track_chain_up (hφ : IsInteractionFunction φ L_φ)
    {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hsol : IsControlledODESolution φ f u x w) {τ w_min c₀ S δ₀ B_m μ_m ε_m c : ℝ}
    (hτ : 0 ≤ τ) (hw_pos : 0 < w_min) (hc_pos : 0 < c₀) (hS : 0 < S) (hδ₀ : 0 ≤ δ₀)
    (hBm : 0 ≤ B_m) (hμm : 0 < μ_m) (hεm : 0 ≤ ε_m) {k : ℕ} (hk : k < N)
    (hw_ch : ∀ j : ℕ, (hj : j < k) → ∀ s ≥ τ, w_min ≤ w s ⟨j, by omega⟩ ⟨j + 1, by omega⟩)
    (hphi_ch : ∀ s ≥ τ, ∀ j : ℕ, (hj : j < k) →
      c₀ ≤ φ |x s ⟨j + 1, by omega⟩ - x s ⟨j, by omega⟩|)
    (hw_oth : ∀ s ≥ τ, ∀ i : Fin N, i.val < k → ∀ q : Fin N,
      q ≠ i → q.val ≠ i.val + 1 → w s i q ≤ δ₀ * Real.exp (-S * (s - τ)))
    (hx_k : ∀ s ≥ τ, |x s ⟨k, hk⟩ - c| ≤ B_m * Real.exp (-μ_m * (s - τ)) + ε_m) :
    ∀ d (hd : d ≤ k), ∃ B ≥ 0, ∃ μ > 0, ∀ t ≥ τ,
      |x t ⟨k - d, by omega⟩ - c| ≤ B * Real.exp (-μ * (t - τ)) + ε_m / (w_min * c₀ / N) ^ d := by
  intro d; induction d with
  | zero => exact fun _ ↦ ⟨B_m, hBm, μ_m, hμm, fun t ht ↦ by simpa using hx_k t ht⟩
  | succ d ih =>
    intro hd; obtain ⟨B_k, hBk, μ_k, hμk, hk_bd⟩ := ih (Nat.le_of_succ_le hd)
    let i : Fin N := ⟨k - (d + 1), by omega⟩; let j : Fin N := ⟨k - d, by omega⟩
    have him : i.val < k := by dsimp [i]; omega
    have hji : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp [i, j]; omega)
    let μp := min μ_k S; let α₀ := w_min * c₀ / N; let μ := min (α₀ / 2) μp
    have hμp : 0 < μp := lt_min hμk hS; have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hα₀ : 0 < α₀ := by positivity
    have htr := agent_track_node_exp_bound hφ hsol hτ hw_pos hc_pos hμp.le hδ₀ le_rfl hBk
      (div_nonneg hεm (pow_nonneg hα₀.le d)) (i := i) (k := j) (c := c)
      (fun s hs ↦ hji ▸ hw_ch i.val him s hs) (fun s hs ↦ hji ▸ hphi_ch s hs i.val him)
      (fun s hs q hqi hqj ↦ (hw_oth s hs i him q hqi fun hq ↦
        hqj (Fin.ext (hq.trans (congrArg Fin.val hji).symm))).trans <| by
          have hexp := Real.exp_le_exp.mpr
            (by nlinarith [min_le_right μ_k S, sub_nonneg.mpr hs] : -S * (s - τ) ≤ -μp * (s - τ))
          linarith [mul_le_mul_of_nonneg_left hexp hδ₀])
      (fun s hs ↦ by
        have hexp := Real.exp_le_exp.mpr
          (by nlinarith [min_le_left μ_k S, sub_nonneg.mpr hs] : -μ_k * (s - τ) ≤ -μp * (s - τ))
        linarith [hk_bd s hs, mul_le_mul_of_nonneg_left hexp hBk])
    refine ⟨|x τ i - c| + 2 * (B_k + 2 * N * δ₀) / α₀, by positivity, μ,
      lt_min (half_pos hα₀) hμp, fun t ht ↦ ?_⟩
    have hbd := htr t ht; dsimp only at hbd
    rw [show (ε_m / α₀ ^ d + 2 * N * 0) / α₀ = ε_m / α₀ ^ (d + 1) by
      rw [mul_zero, add_zero, div_div, pow_succ]] at hbd
    have h2 : |x τ i - c| * Real.exp (-α₀ * (t - τ)) ≤ |x τ i - c| * Real.exp (-μ * (t - τ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [min_le_left (α₀ / 2) μp, half_le_self hα₀.le, sub_nonneg.mpr ht]))
        (abs_nonneg _)
    dsimp only [α₀] at h2 ⊢; linarith only [hbd, h2]

/-- Inductive invariant for prefix chain gathering up to index `k`. -/
abbrev GatherPrefInv (m : MCtrl) (δ₀ η L_box U_box : ℝ)
    (frozen : Fin N → Fin N → Prop) (T_box : Finset (Fin N)) (k : ℕ) (hk : k < N)
    (x₁ xT : Fin N → ℝ) (w₁ wT : Fin N → Fin N → ℝ) : Prop :=
  IsBoundedOpinion xT ∧ IsNetworkWeight wT ∧ ChainL m ⟨k, hk⟩ wT ∧
  (∀ i j : Fin N, frozen i j → wT i j = w₁ i j) ∧
  (∀ i j : Fin N, i ≠ j → ¬ frozen i j → ¬ (i.val < k ∧ j.val = i.val + 1) → wT i j ≤ δ₀) ∧
  (∀ i : Fin N, i.val ≤ k → |xT i - xT ⟨k, hk⟩| ≤ η) ∧
  (∀ i : Fin N, k ≤ i.val → (∀ q : Fin N, ¬ frozen i q) → |xT i - x₁ i| ≤ k * errD N δ₀ m.S) ∧
  (∀ i ∈ T_box, xT i ∈ Icc (L_box - k * errD N δ₀ m.S) (U_box + k * errD N δ₀ m.S))

lemma gather_prefix_nonEmpty (hφ : IsInteractionFunction φ L_φ)
    {x₁ : Fin N → ℝ} (hx₁ : IsBoundedOpinion x₁) {w₁ : Fin N → Fin N → ℝ}
    (hw₁ : IsNetworkWeight w₁) (k_end : ℕ) (hk_end : k_end < N)
    (frozen : Fin N → Fin N → Prop) (hfrozen : ∀ i j : Fin N, frozen i j → k_end < i.val ∧ i ≠ j)
    (T_box : Finset (Fin N)) (hTbox_gt : ∀ i ∈ T_box, k_end < i.val)
    (hTbox_cut : ∀ i ∈ T_box, ∀ q ∉ T_box, ¬ frozen i q)
    {δ₀ η D_c c₀ L_box U_box : ℝ} (hδ₀_pos : 0 < δ₀) (hη_pos : 0 < η) (hDc_nn : 0 ≤ D_c)
    (hc₀_pos : 0 < c₀) (hc₀_lb : ∀ r ∈ Icc (0 : ℝ) D_c, c₀ ≤ φ r)
    (hw₁_le : ∀ i j : Fin N, i ≠ j → ¬ frozen i j → w₁ i j ≤ δ₀)
    (hTbox_init : ∀ i ∈ T_box, x₁ i ∈ Icc L_box U_box)
    (hchain : ∀ j : ℕ, (hj : j < k_end) →
      |x₁ ⟨j + 1, by omega⟩ - x₁ ⟨j, by omega⟩| + 2 * η + 4 * N ^ 2 * δ₀ / m.S ≤ D_c)
    (hδ₀_eta : errD N δ₀ m.S / (m.wP * c₀ / N) ^ N + errD N δ₀ m.S ≤ η / 4) :
    CanSteer φ m x₁ w₁
      (fun xT wT ↦ GatherPrefInv m δ₀ η L_box U_box frozen T_box k_end hk_end x₁ xT w₁ wT) := by
  classical
  let Δ := errD N δ₀ m.S; have hS := m.hS; have hΔ_nn : 0 ≤ Δ := by positivity
  have hw_plus_pos := m.wP_pos; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let α₀ := m.wP * c₀ / N; have hα₀_pos : 0 < α₀ := by positivity
  have hα₀_le : α₀ ≤ 1 := (div_le_one hN_pos).mpr ((mul_le_of_le_one_left hc₀_pos.le
    (by nlinarith [m.hℓP.1, m.hℓP.2, Real.exp_pos (-m.s m.uP)])).trans
    (((hc₀_lb 0 ⟨le_rfl, hDc_nn⟩).trans (hφ.le_one ⟨le_rfl, zero_le_two⟩)).trans
    (Nat.one_le_cast.mpr (by omega))))
  have hind : ∀ k (hk : k ≤ k_end), CanSteer φ m x₁ w₁ (fun xT wT ↦
      GatherPrefInv m δ₀ η L_box U_box frozen T_box k (by omega) x₁ xT w₁ wT) := by
    intro k; induction k with
    | zero => exact fun _ ↦ canSteer_refl hφ hx₁ hw₁ ⟨hx₁, hw₁, fun _ h ↦ absurd h
      (Nat.not_lt_zero _), fun _ _ _ ↦ rfl, fun i j hij hf _ ↦ hw₁_le i j hij hf, fun i hi ↦ by
        rw [show i = ⟨0, by omega⟩ from Fin.ext (Nat.le_zero.mp hi), sub_self, abs_zero]
        exact hη_pos.le, fun _ _ _ ↦ by simp, fun i hi ↦ by simpa using hTbox_init i hi⟩
    | succ k ih =>
      intro hk; refine canSteer_trans hφ (ih (Nat.le_of_succ_le hk)) ?_
      intro x_k w_k ⟨hxk, hwk, hwk_pos, hwk_frz, hwk_le, hxk_eta, hxk_stat, hxk_box⟩
      let kf : Fin N := ⟨k, by omega⟩; let k1f : Fin N := ⟨k + 1, by omega⟩
      let u₀ : Fin N → Fin N → ℝ := fun i j ↦ if i = kf ∧ j = k1f then m.uP
        else if frozen i j ∨ (i.val < k ∧ j.val = i.val + 1) then 0 else m.uM
      have hu₀ i j : u₀ i j ∈ ({0, m.uP, m.uM} : Set ℝ) := by dsimp [u₀]; split_ifs <;> simp
      obtain ⟨hsol, hw0, hx0, hw_zero, hw_minus, hw_plus⟩ := constCtrl_spec hφ hxk hwk u₀ hu₀
      let w := constCtrlW m u₀ w_k; let x := opinionTrajectory φ w x_k
      have hw_frz t i j (hf : frozen i j) : w t i j = w₁ i j := (hw_zero t i j (by
        dsimp [u₀]; split_ifs with h1 h2
        exacts [absurd (congrArg Fin.val h1.1) (by have := (hfrozen i j hf).1; dsimp [kf]; omega),
          rfl, absurd (Or.inl hf) h2])).trans (hwk_frz i j hf)
      have hw_other t (_ : 0 ≤ t) i j (hij : i ≠ j) (hf : ¬ frozen i j)
          (hn : ¬ (i.val < k + 1 ∧ j.val = i.val + 1)) : w t i j ≤ δ₀ * Real.exp (-m.S * t) := by
        dsimp only [w]; rw [hw_minus t i j hij (by
          dsimp [u₀]; split_ifs with h1 h2
          exacts [absurd (by simp [h1.1, h1.2, kf, k1f]) hn,
            h2.elim (fun h ↦ absurd h hf) fun ⟨a, b⟩ ↦ absurd ⟨Nat.lt_succ_of_lt a, b⟩ hn, rfl])]
        exact mul_le_mul_of_nonneg_right
          (hwk_le i j hij hf fun ⟨a, b⟩ ↦ hn ⟨Nat.lt_succ_of_lt a, b⟩) (Real.exp_pos _).le
      have hw_chain j (hj : j < k + 1) t (ht : 1 ≤ t) :
          m.wP ≤ w t ⟨j, by omega⟩ ⟨j + 1, by omega⟩ := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · dsimp only [w]; rw [hw_zero t _ _ (by
            dsimp [u₀]; split_ifs with h1 h2
            exacts [by have := congrArg Fin.val h1.1; dsimp [kf] at this; omega, rfl,
              absurd (Or.inr ⟨hjk, rfl⟩) h2])]; exact hwk_pos j hjk
        · exact hw_plus t ht kf k1f (Fin.ne_of_val_ne (by dsimp [kf, k1f]; omega)) (by simp [u₀])
      have hk1_erase t (ht : 0 ≤ t) i (hik : k + 1 ≤ i.val) (hnf : ∀ q, ¬ frozen i q) :
          |x t i - x_k i| ≤ Δ := by
        have hr := erase_row_disp hφ hwk hsol hw0 hδ₀_pos.le
          (fun q hqi ↦ hwk_le i q hqi.symm (hnf q) (fun ⟨h1, _⟩ ↦ by omega))
          (fun r _ q _ ↦ by
            dsimp [u₀]; split_ifs with h1 h2
            exacts [by have := congrArg Fin.val h1.1; dsimp [kf] at this; omega,
              absurd h2 (fun h ↦ h.elim (hnf q) fun ⟨h1, _⟩ ↦ by omega), rfl]) t ht
        rwa [hx0] at hr
      let S_sub : Finset (Fin N) := Finset.univ.filter fun i ↦ i.val ≤ k + 1
      let M := max (x_k kf) (x_k k1f); let m₀ := min (x_k kf) (x_k k1f)
      have hS_icc t (ht : 0 ≤ t) i (hi : i ∈ S_sub) : x t i ∈ Icc (m₀ - η - Δ) (M + η + Δ) :=
        subset_Icc_at hφ hsol S_sub hS hδ₀_pos ht (fun j hj ↦ by
          rw [hx0]; rcases Nat.lt_or_eq_of_le (Finset.mem_filter.mp hj).2 with hik | hik
          · have := abs_le.mp (hxk_eta j (Nat.lt_succ_iff.mp hik))
            exact ⟨by linarith [min_le_left (x_k kf) (x_k k1f)],
              by linarith [le_max_left (x_k kf) (x_k k1f)]⟩
          · rw [show j = k1f from Fin.ext hik]
            exact ⟨by linarith [min_le_right (x_k kf) (x_k k1f)],
              by linarith [le_max_right (x_k kf) (x_k k1f)]⟩)
          (fun s hs j hj q hq ↦ by
            have := (Finset.mem_filter.mp hj).2
            have : k + 1 < q.val := Nat.lt_of_not_le fun hle ↦ hq (memF hle)
            exact hw_other s hs.1.le j q (Fin.ne_of_val_ne (by omega))
              (fun hf ↦ by have := (hfrozen j q hf).1; omega) (fun ⟨_, h2⟩ ↦ by omega)) i hi
      have hphi_chain t (ht : 0 ≤ t) j (hj : j < k + 1) :
          c₀ ≤ φ |x t ⟨j + 1, by omega⟩ - x t ⟨j, by omega⟩| := by
        have hm1 := hS_icc t ht ⟨j + 1, by omega⟩ (memF (by dsimp; omega))
        have hm0 := hS_icc t ht ⟨j, by omega⟩ (memF (by dsimp; omega))
        have h1 := hxk_stat k1f (by dsimp [k1f]; omega) fun q hf ↦
          by have := (hfrozen k1f q hf).1; dsimp [k1f] at this; omega
        have h2 := hxk_stat kf (by dsimp [kf]; omega) fun q hf ↦
          by have := (hfrozen kf q hf).1; dsimp [kf] at this; omega
        have htri := abs_tri3 (x_k k1f) (x₁ k1f) (x₁ kf) (x_k kf)
        rw [abs_sub_comm (x₁ kf) (x_k kf)] at htri
        have hMm := max_sub_min_eq_abs (x_k kf) (x_k k1f)
        have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : k + 1 ≤ N)
        have h4k : 2 * (k : ℝ) * Δ + 2 * Δ ≤ 4 * N ^ 2 * δ₀ / m.S := by
          rw [show 2 * (k : ℝ) * Δ + 2 * Δ = 4 * ((k : ℝ) + 1) * N * δ₀ / m.S by dsimp [Δ]; ring]
          exact div_le_div_of_nonneg_right (by nlinarith [show 0 ≤ N * δ₀ by positivity]) hS.le
        exact hc₀_lb _ ⟨abs_nonneg _,
          (abs_sub_le_of_Icc hm1 hm0).trans (by linarith [hchain k (by omega)])⟩
      have htrack := track_chain_up hφ hsol (τ := 1) (w_min := m.wP) (c₀ := c₀)
        (S := m.S) (δ₀ := δ₀) (B_m := 0) (μ_m := m.S) (ε_m := Δ) (c := x_k k1f) zero_le_one
        hw_plus_pos hc₀_pos hS hδ₀_pos.le le_rfl hS hΔ_nn (by omega) hw_chain
        (fun s hs ↦ hphi_chain s (zero_le_one.trans hs))
        (fun s hs i _ q hqi hq1 ↦ (hw_other s (zero_le_one.trans hs) i q hqi.symm
          (fun hf ↦ by have := (hfrozen i q hf).1; omega) (fun ⟨_, h2⟩ ↦ hq1 h2)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by nlinarith [show (1 : ℝ) ≤ s from hs])) hδ₀_pos.le))
        (fun s hs ↦ by simpa using hk1_erase s (zero_le_one.trans hs) k1f le_rfl (fun q hf ↦ by
          have := (hfrozen k1f q hf).1; dsimp [k1f] at this; omega))
      have hex_wait (i : {i : Fin N // i.val ≤ k + 1}) :
          ∃ T_i ≥ (1 : ℝ), ∀ t ≥ T_i, |x t i.1 - x_k k1f| ≤ η / 2 := by
        obtain ⟨B_i, _, μ_i, hμi, hbd⟩ := htrack (k + 1 - i.1.val) (Nat.sub_le _ _)
        rw [show (⟨k + 1 - (k + 1 - i.1.val), by omega⟩ : Fin N) = i.1 from
          Fin.ext (by dsimp; omega)] at hbd
        obtain ⟨T_i, hTi⟩ := eventually_atTop.mp (((tendsto_mul_exp_neg_shift B_i μ_i 1
          hμi).eventually (Iio_mem_nhds (by positivity : 0 < η / 4))).and
            (eventually_ge_atTop (1 : ℝ)))
        refine ⟨T_i, (hTi T_i le_rfl).2, fun t ht ↦ ?_⟩
        have hdiv : Δ / α₀ ^ (k + 1 - i.1.val) ≤ Δ / α₀ ^ N := div_le_div_of_nonneg_left hΔ_nn
          (pow_pos hα₀_pos N) (pow_le_pow_of_le_one hα₀_pos.le hα₀_le (by omega))
        have h1 := hbd t ((hTi T_i le_rfl).2.trans ht); have h2 := (hTi t ht).1
        dsimp [α₀, Δ] at *; linarith
      let T_wait : ℝ := 1 + ∑ i : {i : Fin N // i.val ≤ k + 1}, Classical.choose (hex_wait i)
      have hT_wait_i i (hi : i.val ≤ k + 1) : Classical.choose (hex_wait ⟨i, hi⟩) ≤ T_wait := by
        have := Finset.single_le_sum (fun (j : {i : Fin N // i.val ≤ k + 1}) _ ↦
          le_trans zero_le_one (Classical.choose_spec (hex_wait j)).1) (Finset.mem_univ ⟨i, hi⟩)
        dsimp [T_wait]; linarith
      have hT_wait_ge : 1 ≤ T_wait :=
        le_trans (Classical.choose_spec (hex_wait ⟨k1f, le_rfl⟩)).1 (hT_wait_i k1f le_rfl)
      refine ⟨T_wait, fun _ ↦ u₀, w, by linarith, hw0, fun _ _ i j ↦ hu₀ i j, hsol,
        hsol.valid_x T_wait (by linarith), hsol.valid_w T_wait (by linarith),
        fun j hj ↦ hw_chain j hj T_wait hT_wait_ge, fun i j hf ↦ hw_frz T_wait i j hf,
        fun i j hij hf hnot ↦ (hw_other T_wait (by linarith) i j hij hf hnot).trans
          (mul_exp_neg_le hδ₀_pos.le le_rfl hS.le (by linarith)),
        fun i hi ↦ ?_, fun i hik hnf ↦ ?_, fun i hi ↦ ?_⟩
      · have hbd_i := (Classical.choose_spec (hex_wait ⟨i, hi⟩)).2 T_wait (hT_wait_i i hi)
        have hbd_k1 := hk1_erase T_wait (by linarith) k1f le_rfl fun q hf ↦ by
          have := (hfrozen k1f q hf).1; dsimp [k1f] at this; omega
        have htri := abs_sub_le (x T_wait i) (x_k k1f) (x T_wait k1f)
        rw [abs_sub_comm (x_k k1f)] at htri
        have hnn : 0 ≤ Δ / α₀ ^ N := by positivity
        dsimp [α₀, Δ] at *; linarith
      · have h1 := hk1_erase T_wait (by linarith) i hik hnf
        have h2 := hxk_stat i (Nat.le_of_succ_le hik) hnf
        have htri := abs_sub_le (x T_wait i) (x_k i) (x₁ i); push_cast; linarith
      · have hbox := subset_Icc_at hφ hsol T_box hS hδ₀_pos (T := T_wait) (by linarith)
          (fun j hj ↦ by rw [hx0]; exact hxk_box j hj)
          (fun s hs j hj q hq ↦ hw_other s hs.1.le j q (fun h ↦ hq (h ▸ hj))
            (hTbox_cut j hj q hq) (fun ⟨h1, _⟩ ↦ by have := hTbox_gt j hj; omega)) i hi
        exact ⟨by push_cast; linarith [hbox.1], by push_cast; linarith [hbox.2]⟩
  exact hind k_end le_rfl

/-- Inductive invariant for suffix chain gathering down to index `b`. -/
abbrev GatherSuffInv (m : MCtrl) (δ₀ η L_box U_box : ℝ)
    (frozen : Fin N → Fin N → Prop) (T_box : Finset (Fin N)) (b : Fin N)
    (x₁ xT : Fin N → ℝ) (w₁ wT : Fin N → Fin N → ℝ) : Prop :=
  IsBoundedOpinion xT ∧ IsNetworkWeight wT ∧ ChainR m b wT ∧
  (∀ i j : Fin N, frozen i j → wT i j = w₁ i j) ∧
  (∀ i j : Fin N, i ≠ j → ¬ frozen i j → ¬ (b.val < i.val ∧ j.val + 1 = i.val) → wT i j ≤ δ₀) ∧
  (∀ i : Fin N, b.val ≤ i.val → |xT i - xT b| ≤ η) ∧
  (∀ i : Fin N, i.val ≤ b.val → (∀ q : Fin N, ¬ frozen i q) → |xT i - x₁ i| ≤ N * errD N δ₀ m.S) ∧
  (∀ i ∈ T_box, xT i ∈ Icc (L_box - N * errD N δ₀ m.S) (U_box + N * errD N δ₀ m.S))

lemma gather_suffix_nonEmpty (hφ : IsInteractionFunction φ L_φ)
    {x₁ : Fin N → ℝ} (hx₁ : IsBoundedOpinion x₁) {w₁ : Fin N → Fin N → ℝ}
    (hw₁ : IsNetworkWeight w₁) (b : Fin N)
    (frozen : Fin N → Fin N → Prop) (hfrozen : ∀ i j : Fin N, frozen i j → i.val < b.val ∧ i ≠ j)
    (T_box : Finset (Fin N)) (hTbox_lt : ∀ i ∈ T_box, i.val < b.val)
    (hTbox_cut : ∀ i ∈ T_box, ∀ q ∉ T_box, ¬ frozen i q)
    {δ₀ η D_c c₀ L_box U_box : ℝ} (hδ₀_pos : 0 < δ₀) (hη_pos : 0 < η) (hDc_nn : 0 ≤ D_c)
    (hc₀_pos : 0 < c₀) (hc₀_lb : ∀ r ∈ Icc (0 : ℝ) D_c, c₀ ≤ φ r)
    (hw₁_le : ∀ i j : Fin N, i ≠ j → ¬ frozen i j → w₁ i j ≤ δ₀)
    (hTbox_init : ∀ i ∈ T_box, x₁ i ∈ Icc L_box U_box)
    (hchain : ∀ j : ℕ, b.val ≤ j → (hj : j + 1 < N) →
      |x₁ ⟨j + 1, hj⟩ - x₁ ⟨j, by omega⟩| + 2 * η + 4 * N ^ 2 * δ₀ / m.S ≤ D_c)
    (hδ₀_eta : errD N δ₀ m.S / (m.wP * c₀ / N) ^ N + errD N δ₀ m.S ≤ η / 4) :
    CanSteer φ m x₁ w₁
      (fun xT wT ↦ GatherSuffInv m δ₀ η L_box U_box frozen T_box b x₁ xT w₁ wT) := by
  have hS := m.hS; let k_end := (Fin.rev b).val; have hk_end : k_end < N := (Fin.rev b).isLt
  have hmb : k_end = N - 1 - b.val := by simp [k_end, Fin.val_rev]; omega
  let frozen' : Fin N → Fin N → Prop := fun i j ↦ frozen i.rev j.rev
  let T_box' := Finset.univ.filter fun i : Fin N ↦ i.rev ∈ T_box
  obtain ⟨T, u, w, hT, hw0, hu, hsol, hx', hw', hw_ch, hw_frz, hw_le, hx_eta, hx_stat, hx_box⟩ :=
    canSteer_revNeg hφ (gather_prefix_nonEmpty hφ (isBoundedOpinion_revNeg.mpr hx₁)
      (isNetworkWeight_revMat.mpr hw₁) k_end hk_end frozen'
      (fun i j h ↦ let ⟨h1, h2⟩ := hfrozen _ _ h
        ⟨by simp [hmb, Fin.val_rev] at *; omega, fun heq ↦ h2 (congrArg Fin.rev heq)⟩) T_box'
      (fun i hi ↦ by
        have h1 := hTbox_lt _ (Finset.mem_filter.mp hi).2; simp [hmb, Fin.val_rev] at *; omega)
      (fun i hi q hq ↦ hTbox_cut _ (Finset.mem_filter.mp hi).2 _
        fun hq' ↦ hq (memF (by simpa using hq')))
      (L_box := -U_box) (U_box := -L_box) hδ₀_pos hη_pos hDc_nn hc₀_pos hc₀_lb
      (fun i j hij hnf ↦ hw₁_le _ _ (Fin.rev_injective.ne hij) hnf)
      (fun i hi ↦ let hmem := hTbox_init _ (Finset.mem_filter.mp hi).2
        ⟨by dsimp [revNeg]; linarith [hmem.2], by dsimp [revNeg]; linarith [hmem.1]⟩)
      (fun j hj ↦ by
        let k := N - 1 - (j + 1); have hk_b : b.val ≤ k := by dsimp [k] at *; omega
        have hk1 : k + 1 < N := by dsimp [k] at *; omega
        have hj1 : (Fin.rev ⟨j + 1, by omega⟩ : Fin N) = ⟨k, by omega⟩ :=
          Fin.ext (by simp [k, Fin.val_rev]; omega)
        have hj0 : (Fin.rev ⟨j, by omega⟩ : Fin N) = ⟨k + 1, hk1⟩ :=
          Fin.ext (by simp [k, Fin.val_rev]; omega)
        dsimp only [revNeg]; rw [hj1, hj0, abs_neg_sub_neg, abs_sub_comm]; exact hchain k hk_b hk1)
      hδ₀_eta)
  have hmN : (k_end : ℝ) * errD N δ₀ m.S ≤ N * errD N δ₀ m.S :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_end.le) (by positivity)
  refine ⟨T, u, w, hT, hw0, hu, hsol, isBoundedOpinion_revNeg.mp hx', isNetworkWeight_revMat.mp hw',
    (chainL_rev b).mp hw_ch,
    fun i j hf ↦ by simpa [revMat] using hw_frz i.rev j.rev (by simpa [frozen'] using hf),
    fun i j hij hf hnot ↦ by
      simpa [revMat] using hw_le i.rev j.rev (Fin.rev_injective.ne hij)
        (by simpa [frozen'] using hf) (fun ⟨h1, h2⟩ ↦ by
          apply hnot; simp only [Fin.val_rev, hmb] at h1 h2; exact ⟨by omega, by omega⟩),
    fun i hi ↦ by
      have h1 := hx_eta i.rev (by simp [hmb, Fin.val_rev]; omega)
      dsimp only [revNeg] at h1; rw [Fin.eta, Fin.rev_rev, Fin.rev_rev, abs_neg_sub_neg] at h1
      exact h1,
    fun i hi hnf ↦ by
      have h1 := hx_stat i.rev (by simp [hmb, Fin.val_rev]; omega)
        (fun q hq ↦ hnf q.rev (by simpa [frozen'] using hq))
      dsimp only [revNeg] at h1; rw [Fin.rev_rev, abs_neg_sub_neg] at h1; exact h1.trans hmN,
    fun i hi ↦ by
      have hmem := hx_box i.rev (memF (by simpa using hi))
      dsimp only [revNeg] at hmem; rw [Fin.rev_rev] at hmem
      exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩⟩

end Helpers

end Papers.arxiv_2404_09849
