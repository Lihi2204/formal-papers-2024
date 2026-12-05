module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pansheng Li, Dongling Wang, "Asymptotic
   Stability of Many Numerical Schemes for Phase-Field Modeling", arXiv:2411.06943,
   https://arxiv.org/abs/2411.06943, DOI: https://doi.org/10.1007/s10915-025-03147-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.MonotoneCubic
public import Papers.arxiv_2411_06943.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit and Implicit Euler Schemes for the Scalar Allen--Cahn ODE

Formalizes under standard Lean axioms Section 2 (`\label{sec:firstorder}`, lines 185--356 of
`V4.tex`) of Pansheng Li and Dongling Wang, *Asymptotic
Stability of Many Numerical Schemes for Phase-Field Modeling*, `arXiv:2411.06943v1`: explicit
Euler (`\label{eq:EE}`, Lemma 2.1, Theorem 2.2, Theorem 2.3 /
`\label{eq6:EE}`) and implicit Euler (`\label{eq:IE}`, Theorem 2.4). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2411_06943

private lemma forall_pos_iff_succ (R : ℕ → ℕ → Prop) :
    (∀ n : ℕ, 1 ≤ n → R (n - 1) n) ↔ ∀ n : ℕ, R n (n + 1) :=
  ⟨fun h n ↦ by simpa using h (n + 1) (by omega), fun h n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using h k⟩
private lemma sol_iff_eq_seq (R : ℝ → ℝ → Prop) (s : ℝ → ℝ) (u₀ : ℝ) (u seq : ℕ → ℝ)
    (hR : ∀ x y, R x y ↔ y = s x) (hz : seq 0 = u₀) (hs : ∀ n, seq (n + 1) = s (seq n)) :
    (u 0 = u₀ ∧ ∀ n, R (u n) (u (n + 1))) ↔ u = seq := by
  simp_rw [hR]; refine ⟨fun ⟨hu0, hstep⟩ ↦ funext fun n ↦ ?_, fun h0 ↦ h0 ▸ ⟨hz, hs⟩⟩
  induction n with | zero => exact hu0.trans hz.symm | succ k ih => rw [hstep k, ih, hs]
private lemma seq_eq_sign_of_fixed {F : ℝ → ℕ → ℝ} {s : ℝ → ℝ} (hz : ∀ v, F v 0 = v)
    (hs : ∀ v n, F v (n + 1) = s (F v n)) (s0 : s 0 = 0) (s1 : s 1 = 1) (sm1 : s (-1) = -1)
    {u₀ : ℝ} (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)) (n : ℕ) : F u₀ n = Real.sign u₀ := by
  have hsn : Real.sign (-1 : ℝ) = -1 := Real.sign_of_neg (by norm_num)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₀
  induction n with
  | zero => rw [hz]; rcases hu₀ with rfl | rfl | rfl <;> simp [hsn]
  | succ k ih => rw [hs, ih]; rcases hu₀ with rfl | rfl | rfl <;> simp [hsn, s0, s1, sm1]
private lemma step_inv {F : ℕ → ℝ} {s : ℝ → ℝ} (I : ℝ → Prop) (rel : ℝ → ℝ → Prop)
    (hz : I (F 0)) (hs : ∀ n, F (n + 1) = s (F n))
    (hI : ∀ v, I v → I (s v) ∧ rel v (s v)) : ∀ n : ℕ, I (F n) ∧ rel (F n) (F (n + 1))
  | 0 => by rw [hs 0]; exact ⟨hz, (hI _ hz).2⟩
  | k + 1 => by
    have h1 : I (F (k + 1)) := hs k ▸ (hI _ (step_inv I rel hz hs hI k).1).1
    exact ⟨h1, hs (k + 1) ▸ (hI _ h1).2⟩
private lemma convergesMonotonically_const_sign (u₀ : ℝ) :
    ConvergesMonotonicallyToSteadyState u₀ (fun _ ↦ Real.sign u₀) :=
  convergesMonotonicallyToSteadyState_iff.mpr ⟨isMonotoneSeq_iff.mpr (Or.inl monotone_const),
    convergesToSteadyState_of_forall_pos fun _ _ ↦ rfl⟩
private lemma converges_of_pos_step {ε u₀ : ℝ} (hε : 0 < ε) (R : ℝ → ℝ → ℝ) (F : ℝ → ℕ → ℝ)
    (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ)) (hcont : Continuous fun p : ℝ × ℝ ↦ R p.1 p.2)
    (hdiag : ∀ L : ℝ, R L L = reaction L / ε ^ 2) (hstepR : ∀ v₀ n, R (F v₀ n) (F v₀ (n + 1)) = 0)
    (hz : ∀ v₀, F v₀ 0 = v₀) (hneg : ∀ v₀ n, F (-v₀) n = -F v₀ n)
    (hgt : ∀ v₀, 1 < v₀ → (v₀ = u₀ ∨ v₀ = -u₀) → ∀ n, 1 ≤ F v₀ n ∧ F v₀ (n + 1) ≤ F v₀ n)
    (hin : ∀ v₀, v₀ ∈ Set.Ioo 0 1 → (v₀ = u₀ ∨ v₀ = -u₀) →
      ∀ n, F v₀ n ≤ 1 ∧ F v₀ n ≤ F v₀ (n + 1)) :
    ConvergesMonotonicallyToSteadyState u₀ (F u₀) := by
  have hfix : ∀ L : ℝ, 0 < L → R L L = 0 → L = 1 := fun L hL h0 ↦
    eq_one_of_reaction_eq_zero_of_pos hL
      (((div_eq_zero_iff.mp (hdiag L ▸ h0))).resolve_right (sq_pos_of_pos hε).ne')
  have hpos : ∀ v₀, 1 < v₀ ∨ v₀ ∈ Set.Ioo 0 1 → (v₀ = u₀ ∨ v₀ = -u₀) →
      ConvergesMonotonicallyToSteadyState v₀ (F v₀) := fun v₀ hv hv_eq ↦
    hv.elim (fun hv_gt ↦ convergesMonotonicallyToSteadyState_of_antitone_ge_one (G := R) hv_gt
      (hz v₀) (fun n ↦ (hgt v₀ hv_gt hv_eq n).1) (fun n ↦ (hgt v₀ hv_gt hv_eq n).2) hcont
      (hstepR v₀) fun L hL ↦ hfix L (zero_lt_one.trans_le hL.1))
      fun hv_in ↦ convergesMonotonicallyToSteadyState_of_monotone_le_one (G := R) hv_in (hz v₀)
        (fun n ↦ (hin v₀ hv_in hv_eq n).1) (fun n ↦ (hin v₀ hv_in hv_eq n).2) hcont (hstepR v₀)
        fun L hL ↦ hfix L (hv_in.1.trans_le hL.1)
  refine (trichotomy_of_notMem_equilibria hu₀).elim (fun hp ↦ hpos u₀ hp (Or.inl rfl)) fun hn ↦ ?_
  have heq : (fun n ↦ -F (-u₀) n) = F u₀ := funext fun n ↦ by rw [hneg, neg_neg]
  simpa only [neg_neg, heq] using (hpos (-u₀) hn (Or.inr rfl)).neg

/-! ### 1. Explicit Euler scheme equations, step map, and unique solvability -/

/-- One-step residual $(u_n - u_{n-1}) / h + f(u_{n-1}) / \varepsilon^2$ of explicit Euler. -/
noncomputable def eeResidual (ε h uPrev uNext : ℝ) : ℝ :=
  (uNext - uPrev) / h + reaction uPrev / ε ^ 2
theorem eeResidual_def :
    eeResidual = fun ε h uPrev uNext ↦ (uNext - uPrev) / h + reaction uPrev / ε ^ 2 := by rfl
@[simp low, grind =] theorem eeResidual_apply (ε h x y : ℝ) :
    eeResidual ε h x y = (y - x) / h + reaction x / ε ^ 2 := by rfl
/-- Relational solution predicate for the explicit Euler scheme starting from $u(0) = u_0$. -/
def IsEESol (ε h u₀ : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → eeResidual ε h (u (n - 1)) (u n) = 0
theorem isEESol_def (ε h u₀ : ℝ) (u : ℕ → ℝ) :
    IsEESol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → eeResidual ε h (u (n - 1)) (u n) = 0 := by rfl
@[simp, grind =] theorem isEESol_iff {ε h u₀ : ℝ} {u : ℕ → ℝ} :
    IsEESol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → eeResidual ε h (u (n - 1)) (u n) = 0 := by rfl
/-- Forward-index characterization of `IsEESol`. -/
theorem isEESol_iff_succ {ε h u₀ : ℝ} {u : ℕ → ℝ} :
    IsEESol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, eeResidual ε h (u n) (u (n + 1)) = 0 :=
  isEESol_iff.trans
    (and_congr_right' (forall_pos_iff_succ fun a b ↦ eeResidual ε h (u a) (u b) = 0))
/-- Explicit Euler update map $u \mapsto u - \frac{h}{\varepsilon^2}(u^3 - u)$. -/
noncomputable def eeStep (ε h u : ℝ) : ℝ := u - h / ε ^ 2 * reaction u
theorem eeStep_def (ε h : ℝ) : eeStep ε h = fun u ↦ u - h / ε ^ 2 * reaction u := by rfl
@[simp low, grind =] theorem eeStep_apply (ε h u : ℝ) :
    eeStep ε h u = u - h / ε ^ 2 * reaction u := by rfl
@[simp] theorem eeStep_neg (ε h u : ℝ) : eeStep ε h (-u) = -eeStep ε h u := by
  simp only [eeStep_apply, reaction_neg]; ring
/-- Recursive trajectory $(u_n)_{n \in \mathbb{N}}$ generated by iterating `eeStep` from $u_0$. -/
noncomputable def eeSeq (ε h u₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | n + 1 => eeStep ε h (eeSeq ε h u₀ n)
@[simp] theorem eeSeq_zero (ε h u₀ : ℝ) : eeSeq ε h u₀ 0 = u₀ := by rfl
@[simp] theorem eeSeq_succ (ε h u₀ : ℝ) (n : ℕ) :
    eeSeq ε h u₀ (n + 1) = eeStep ε h (eeSeq ε h u₀ n) := by rfl
@[simp] theorem eeSeq_neg (ε h u₀ : ℝ) (n : ℕ) : eeSeq ε h (-u₀) n = -eeSeq ε h u₀ n := by
  induction n with | zero => rfl | succ k ih => rw [eeSeq_succ, eeSeq_succ, ih, eeStep_neg]
/-- Critical step-size threshold $h^*(u_0, \varepsilon)$ for monotonicity of explicit Euler. -/
noncomputable def eeThreshold (ε u₀ : ℝ) : ℝ :=
  if 1 < |u₀| then ε ^ 2 / (u₀ ^ 2 + |u₀|) else ε ^ 2 / 2
theorem eeThreshold_def (ε u₀ : ℝ) :
    eeThreshold ε u₀ = if 1 < |u₀| then ε ^ 2 / (u₀ ^ 2 + |u₀|) else ε ^ 2 / 2 := by rfl
@[simp] theorem eeThreshold_neg (ε u₀ : ℝ) : eeThreshold ε (-u₀) = eeThreshold ε u₀ := by
  simp only [eeThreshold_def, abs_neg, neg_sq]
private lemma eeStep_sub_one (ε h v : ℝ) :
    eeStep ε h v - 1 = (v - 1) * (1 - h / ε ^ 2 * (v ^ 2 + v)) := by
  simp only [eeStep_apply, reaction_apply]; ring
private lemma eeSeq_eq_sign_of_mem_all (ε h : ℝ) {u₀ : ℝ} (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ))
    (n : ℕ) : eeSeq ε h u₀ n = Real.sign u₀ :=
  seq_eq_sign_of_fixed (eeSeq_zero ε h) (eeSeq_succ ε h) (by simp [eeStep_apply])
    (by simp [eeStep_apply]) (by simp [eeStep_apply]) hu₀ n
/-- At any equilibrium $u_0 \in \{0, 1, -1\}$, `eeSeq` equals $\mathrm{sign}(u_0)$ ($n \ge 1$). -/
theorem eeSeq_eq_sign_of_mem_equilibria (ε h : ℝ) {u₀ : ℝ} (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ))
    {n : ℕ} (hn : 1 ≤ n) : eeSeq ε h u₀ n = Real.sign u₀ :=
  Nat.le_induction (eeSeq_eq_sign_of_mem_all ε h hu₀ 1)
    (fun k _ _ ↦ eeSeq_eq_sign_of_mem_all ε h hu₀ (k + 1)) n hn
/-- Exact one-step discrete energy identity for `eeStep` when $\varepsilon \ne 0$. -/
theorem ee_energy_identity {ε : ℝ} (hε : ε ≠ 0) (h v : ℝ) :
    energy ε (eeStep ε h v) - energy ε v +
      h / (4 * ε ^ 4) * reaction v * (eeStep ε h v + v) *
        ((eeStep ε h v) ^ 2 + v ^ 2 - 2) = 0 := by
  rw [energy_apply_explicit, energy_apply_explicit, eeStep_apply, reaction_apply]
  field_simp; ring

section ExplicitEulerAnalysis
variable {ε h : ℝ}

/-- For $\varepsilon, h > 0$, `eeResidual` vanishes iff $u_{\mathrm{next}}$ equals `eeStep`. -/
theorem eeResidual_eq_zero_iff {x y : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    eeResidual ε h x y = 0 ↔ y = eeStep ε h x := by
  rw [eeResidual_apply, eeStep_apply]
  have hε_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'; have hh_ne : h ≠ 0 := hh.ne'
  refine ⟨fun h0 ↦ eq_of_sub_eq_zero (by field_simp at h0 ⊢; linarith), fun h0 ↦ ?_⟩
  rw [h0]; field_simp; ring
/-- For $\varepsilon > 0$ and $h > 0$, `IsEESol` holds iff $u$ equals `eeSeq`. -/
theorem isEESol_iff_eq_eeSeq {u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε) (hh : 0 < h) :
    IsEESol ε h u₀ u ↔ u = eeSeq ε h u₀ :=
  isEESol_iff_succ.trans (sol_iff_eq_seq (fun a b ↦ eeResidual ε h a b = 0) (eeStep ε h) u₀ u
    (eeSeq ε h u₀) (fun _ _ ↦ eeResidual_eq_zero_iff hε hh) rfl (eeSeq_succ ε h u₀))
/-- Unique solvability of the explicit Euler scheme for $\varepsilon > 0$ and $h > 0$. -/
theorem existsUnique_isEESol (hε : 0 < ε) (hh : 0 < h) (u₀ : ℝ) :
    ∃! u : ℕ → ℝ, IsEESol ε h u₀ u :=
  ⟨eeSeq ε h u₀, (isEESol_iff_eq_eeSeq hε hh).mpr rfl,
    fun _ hu ↦ (isEESol_iff_eq_eeSeq hε hh).mp hu⟩

/-! ### 2. Convergence to wrong steady states for arbitrary step size -/

/-- For $\varepsilon, h > 0$, some $u_0 > 1$ has $u_n = -1$ ($n \ge 1$) and wrong steady state. -/
theorem ee_exists_pos_wrongSteadyState (hε : 0 < ε) (hh : 0 < h) :
    ∃ u₀ : ℝ, 1 < u₀ ∧ (∀ n : ℕ, 1 ≤ n → eeSeq ε h u₀ n = -1) ∧
      ConvergesToWrongSteadyState u₀ (eeSeq ε h u₀) := by
  let g : ℝ → ℝ := fun v ↦ eeStep ε h v + 1
  have hg_eq : g = fun v ↦ -Polynomial.evalCubic (h / ε ^ 2) 0 (-(1 + h / ε ^ 2)) (-1) v :=
    funext fun v ↦ by
      simp only [g, eeStep_apply, reaction_apply, Polynomial.evalCubic_apply]; ring
  have hg_cont : Continuous g := hg_eq ▸ (Polynomial.continuous_evalCubic _ _ _ _).neg
  have hg_bot : Filter.Tendsto g Filter.atTop Filter.atBot := hg_eq ▸
    Filter.tendsto_neg_atTop_atBot.comp
      (Polynomial.tendsto_evalCubic_atTop_of_pos (div_pos hh (sq_pos_of_pos hε)) _ _ _)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (hg_bot.eventually (Filter.eventually_le_atBot 0))
  obtain ⟨u₀, hu₀_mem, hu₀_root⟩ := intermediate_value_Icc' (zero_le_one.trans (le_max_left 1 B))
    hg_cont.continuousOn ⟨hB _ (le_max_right 1 B), by simp [g, eeStep_apply, zero_le_one]⟩
  have hu₀_gt : 1 < u₀ := by
    by_contra hnot
    have hnp := mul_nonpos_of_nonneg_of_nonpos (div_pos hh (sq_pos_of_pos hε)).le
      (reaction_nonpos_of_mem_Icc ⟨hu₀_mem.1, le_of_not_gt hnot⟩)
    linarith [hu₀_root, show 0 < g u₀ by simp only [g, eeStep_apply]; linarith [hu₀_mem.1]]
  have hconst : ∀ n : ℕ, 1 ≤ n → eeSeq ε h u₀ n = -1 := Nat.le_induction
    (by rw [eeSeq_succ, eeSeq_zero]; linarith [show eeStep ε h u₀ + 1 = 0 from hu₀_root])
    fun k _ ih ↦ by rw [eeSeq_succ, ih, eeStep_apply, reaction_neg_one, mul_zero, sub_zero]
  exact ⟨u₀, hu₀_gt, hconst,
    convergesToWrongSteadyState_of_forall_pos_eq_neg_one (zero_lt_one.trans hu₀_gt) hconst⟩
/-- Negative counterpart: for $\varepsilon, h > 0$, some $u_0 < -1$ has $u_n = 1$ ($n \ge 1$). -/
theorem ee_exists_neg_wrongSteadyState (hε : 0 < ε) (hh : 0 < h) :
    ∃ u₀ : ℝ, u₀ < -1 ∧ (∀ n : ℕ, 1 ≤ n → eeSeq ε h u₀ n = 1) ∧
      ConvergesToWrongSteadyState u₀ (eeSeq ε h u₀) := by
  obtain ⟨v₀, hv₀, hconst, _⟩ := ee_exists_pos_wrongSteadyState hε hh
  have hneg : ∀ n : ℕ, 1 ≤ n → eeSeq ε h (-v₀) n = 1 := fun n hn ↦ by
    rw [eeSeq_neg, hconst n hn, neg_neg]
  exact ⟨-v₀, by linarith, hneg,
    convergesToWrongSteadyState_of_forall_pos_eq_one (by linarith) hneg⟩
/-- For $\varepsilon, h > 0$, some $|u_0| > 1$ makes `eeSeq` converge to a wrong steady state. -/
theorem ee_exists_wrongSteadyState (hε : 0 < ε) (hh : 0 < h) :
    ∃ u₀ : ℝ, 1 < |u₀| ∧ ConvergesToWrongSteadyState u₀ (eeSeq ε h u₀) :=
  let ⟨u₀, hu₀, _, hw⟩ := ee_exists_pos_wrongSteadyState hε hh
  ⟨u₀, hu₀.trans_le (le_abs_self u₀), hw⟩
/-- Relational form of wrong steady-state existence for `IsEESol` at arbitrary step $h > 0$. -/
theorem ee_exists_wrongSteadyState_isEESol (hε : 0 < ε) (hh : 0 < h) :
    ∃ u₀ : ℝ, 1 < |u₀| ∧ ∀ u : ℕ → ℝ, IsEESol ε h u₀ u → ConvergesToWrongSteadyState u₀ u :=
  let ⟨u₀, hu₀, hw⟩ := ee_exists_wrongSteadyState hε hh
  ⟨u₀, hu₀, fun _ hu ↦ (isEESol_iff_eq_eeSeq hε hh).mp hu ▸ hw⟩

/-! ### 3. Critical step threshold, monotone convergence, and sharpness -/

theorem eeThreshold_of_one_lt_abs {u₀ : ℝ} (hu₀ : 1 < |u₀|) :
    eeThreshold ε u₀ = ε ^ 2 / (u₀ ^ 2 + |u₀|) := by simp only [eeThreshold_def, hu₀, ↓reduceIte]
theorem eeThreshold_of_abs_le_one {u₀ : ℝ} (hu₀ : |u₀| ≤ 1) :
    eeThreshold ε u₀ = ε ^ 2 / 2 := by simp only [eeThreshold_def, not_lt.mpr hu₀, ↓reduceIte]
/-- Strict positivity of `eeThreshold ε u₀` for $\varepsilon > 0$. -/
theorem eeThreshold_pos (hε : 0 < ε) (u₀ : ℝ) : 0 < eeThreshold ε u₀ := by
  rw [eeThreshold_def]; split_ifs with h
  · exact div_pos (sq_pos_of_pos hε) (by positivity)
  · exact div_pos (sq_pos_of_pos hε) (by norm_num)
/-- Global infimum $\inf_{u_0 \in \mathbb{R}} h^*(u_0, \varepsilon) = 0$ for $\varepsilon > 0$. -/
theorem sInf_range_eeThreshold (hε : 0 < ε) :
    BddBelow (Set.range (eeThreshold ε)) ∧ sInf (Set.range (eeThreshold ε)) = 0 := by
  refine sInf_range_eq_zero_of_pos_of_tendsto (eeThreshold_pos hε)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := ε ^ 2)).div_atTop Filter.tendsto_id)
      (Filter.Eventually.of_forall fun u₀ ↦ (eeThreshold_pos hε u₀).le)
      (Filter.eventually_atTop.mpr ⟨2, fun u₀ hu₀ ↦ ?_⟩))
  have hp : 0 < u₀ := by linarith
  rw [eeThreshold_of_one_lt_abs (by rw [abs_of_pos hp]; linarith), abs_of_pos hp]
  exact div_le_div_of_nonneg_left (sq_pos_of_pos hε).le hp (by simp only [id_eq]; nlinarith)
/-- Relational form of equilibrium stationarity for `IsEESol` when $u_0 \in \{0, 1, -1\}$. -/
theorem isEESol_eq_sign_of_mem_equilibria {u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε) (hh : 0 < h)
    (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)) (hsol : IsEESol ε h u₀ u) {n : ℕ} (hn : 1 ≤ n) :
    u n = Real.sign u₀ :=
  (isEESol_iff_eq_eeSeq hε hh).mp hsol ▸ eeSeq_eq_sign_of_mem_equilibria ε h hu₀ hn
private lemma eeSeq_inv_gt {u₀ : ℝ} (hε : 0 < ε) (hu₀ : 1 < u₀)
    (hh : h ∈ Set.Ioc 0 (eeThreshold ε u₀)) (n : ℕ) :
    (1 ≤ eeSeq ε h u₀ n ∧ eeSeq ε h u₀ n ≤ u₀) ∧ eeSeq ε h u₀ (n + 1) ≤ eeSeq ε h u₀ n := by
  have hh_le : h ≤ ε ^ 2 / (u₀ ^ 2 + u₀) := by
    simpa only [eeThreshold_of_one_lt_abs (hu₀.trans_le (le_abs_self u₀)),
      abs_of_pos (zero_lt_one.trans hu₀)] using hh.2
  refine step_inv (fun v ↦ 1 ≤ v ∧ v ≤ u₀) (fun a b ↦ b ≤ a) ⟨hu₀.le, le_rfl⟩ (eeSeq_succ ε h u₀)
    (fun v ⟨hv1, hvu⟩ ↦ ?_) n
  have hv_den : 0 < v ^ 2 + v := by positivity
  have hbd := hh_le.trans (div_le_div_of_nonneg_left (sq_pos_of_pos hε).le hv_den (by nlinarith))
  have hratio : h / ε ^ 2 * (v ^ 2 + v) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (sq_pos_of_pos hε)]; exact (le_div_iff₀ hv_den).mp hbd
  have hnn1 := (eeStep_sub_one ε h v).symm ▸ mul_nonneg
    (by linarith : 0 ≤ v - 1) (by linarith : 0 ≤ 1 - h / ε ^ 2 * (v ^ 2 + v))
  have hnn2 := mul_nonneg (div_pos hh.1 (sq_pos_of_pos hε)).le (reaction_nonneg_of_one_le hv1)
  have hle : eeStep ε h v ≤ v := by rw [eeStep_apply]; linarith
  exact ⟨⟨by linarith, hle.trans hvu⟩, hle⟩
private lemma eeSeq_inv_Ioo {u₀ : ℝ} (hε : 0 < ε) (hu₀ : u₀ ∈ Set.Ioo 0 1)
    (hh : h ∈ Set.Ioc 0 (eeThreshold ε u₀)) (n : ℕ) :
    (u₀ ≤ eeSeq ε h u₀ n ∧ eeSeq ε h u₀ n ≤ 1) ∧ eeSeq ε h u₀ n ≤ eeSeq ε h u₀ (n + 1) := by
  have habs : |u₀| ≤ 1 := abs_le.mpr ⟨by linarith [hu₀.1], hu₀.2.le⟩
  have hh_le : h ≤ ε ^ 2 / 2 := by simpa only [eeThreshold_of_abs_le_one habs] using hh.2
  refine step_inv (fun v ↦ u₀ ≤ v ∧ v ≤ 1) (· ≤ ·) ⟨le_rfl, hu₀.2.le⟩ (eeSeq_succ ε h u₀)
    (fun v ⟨hvu, hv1⟩ ↦ ?_) n
  have hv0 : 0 ≤ v := hu₀.1.le.trans hvu; have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hratio : h / ε ^ 2 * (v ^ 2 + v) ≤ 1 := by
    nlinarith [div_pos hh.1 hε2, (div_le_iff₀ hε2).mpr (by linarith : h ≤ 1 / 2 * ε ^ 2),
      show v ^ 2 + v ≤ 2 by nlinarith]
  have hnp1 := (eeStep_sub_one ε h v).symm ▸ mul_nonpos_of_nonpos_of_nonneg
    (by linarith : v - 1 ≤ 0) (by linarith : 0 ≤ 1 - h / ε ^ 2 * (v ^ 2 + v))
  have hnp := mul_nonpos_of_nonneg_of_nonpos (div_pos hh.1 hε2).le
    (reaction_nonpos_of_mem_Icc ⟨hv0, hv1⟩)
  have hge : v ≤ eeStep ε h v := by rw [eeStep_apply]; linarith
  exact ⟨⟨hvu.trans hge, by linarith⟩, hge⟩
/-- For $\varepsilon > 0$, $u_0 \notin \{0, 1, -1\}$, and $h \in (0, h^*(u_0, \varepsilon)]$,
`eeSeq` converges monotonically to $\mathrm{sign}(u_0)$. -/
theorem ee_convergesMonotonically_of_le_threshold {u₀ : ℝ} (hε : 0 < ε)
    (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ)) (hh : h ∈ Set.Ioc 0 (eeThreshold ε u₀)) :
    ConvergesMonotonicallyToSteadyState u₀ (eeSeq ε h u₀) := by
  have hhv : ∀ {v₀ : ℝ}, v₀ = u₀ ∨ v₀ = -u₀ → h ∈ Set.Ioc 0 (eeThreshold ε v₀) :=
    fun h0 ↦ h0.elim (· ▸ hh) fun h1 ↦ h1 ▸ (eeThreshold_neg ε u₀).symm ▸ hh
  exact converges_of_pos_step hε (eeResidual ε h) (eeSeq ε h) hu₀
    (((continuous_snd.sub continuous_fst).div_const h).add
      ((continuous_reaction.comp continuous_fst).div_const (ε ^ 2)))
    (fun L ↦ by rw [eeResidual_apply, sub_self, zero_div, zero_add])
    (fun _ _ ↦ (eeResidual_eq_zero_iff hε hh.1).mpr rfl) (eeSeq_zero ε h) (eeSeq_neg ε h)
    (fun _ hv heq n ↦ ⟨(eeSeq_inv_gt hε hv (hhv heq) n).1.1, (eeSeq_inv_gt hε hv (hhv heq) n).2⟩)
    fun _ hv heq n ↦ ⟨(eeSeq_inv_Ioo hε hv (hhv heq) n).1.2, (eeSeq_inv_Ioo hε hv (hhv heq) n).2⟩
/-- Relational form of monotone steady-state convergence for `IsEESol`. -/
theorem isEESol_convergesMonotonically_of_le_threshold {u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε)
    (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ)) (hh : h ∈ Set.Ioc 0 (eeThreshold ε u₀))
    (hsol : IsEESol ε h u₀ u) : ConvergesMonotonicallyToSteadyState u₀ u :=
  (isEESol_iff_eq_eeSeq hε hh.1).mp hsol ▸ ee_convergesMonotonically_of_le_threshold hε hu₀ hh
/-- Complete asymptotic stability of explicit Euler when $h \in (0, h^*(u_0, \varepsilon)]$. -/
theorem ee_asymptotic_stability {u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε)
    (hh : h ∈ Set.Ioc 0 (eeThreshold ε u₀)) (hsol : IsEESol ε h u₀ u) :
    (u₀ ∈ ({0, 1, -1} : Set ℝ) → ∀ n : ℕ, 1 ≤ n → u n = Real.sign u₀) ∧
      ConvergesMonotonicallyToSteadyState u₀ u := by
  refine ⟨fun hu₀ _ hn ↦ isEESol_eq_sign_of_mem_equilibria hε hh.1 hu₀ hsol hn, ?_⟩
  by_cases hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)
  · exact (isEESol_iff_eq_eeSeq hε hh.1).mp hsol ▸
      funext (eeSeq_eq_sign_of_mem_all ε h hu₀) ▸ convergesMonotonically_const_sign u₀
  · exact isEESol_convergesMonotonically_of_le_threshold hε hu₀ hh hsol
/-- Pointwise sharpness of `eeThreshold` for $|u_0| > 1$: when $h > h^*(u_0, \varepsilon)$,
`eeSeq` overshoots $\mathrm{sign}(u_0)$ at step $1$ and fails to converge monotonically. -/
theorem ee_not_convergesMonotonically_of_gt_threshold {u₀ : ℝ} (hε : 0 < ε) (hu₀ : 1 < |u₀|)
    (hh : eeThreshold ε u₀ < h) : ¬ ConvergesMonotonicallyToSteadyState u₀ (eeSeq ε h u₀) := by
  refine not_convergesMonotonicallyToSteadyState_of_overshoot hu₀ rfl ?_
  rw [eeThreshold_of_one_lt_abs hu₀] at hh
  have hov : ∀ {v₀ : ℝ}, 1 < v₀ → ε ^ 2 / (v₀ ^ 2 + v₀) < h → eeStep ε h v₀ < 1 :=
      fun {v₀} hv₀ hhv ↦ by
    have hgt1 : 1 < h / ε ^ 2 * (v₀ ^ 2 + v₀) := by
      rw [div_mul_eq_mul_div, one_lt_div (sq_pos_of_pos hε)]
      exact (div_lt_iff₀ (by positivity)).mp hhv
    linarith [(eeStep_sub_one ε h v₀).symm ▸ mul_neg_of_pos_of_neg
      (by linarith : 0 < v₀ - 1) (by linarith : 1 - h / ε ^ 2 * (v₀ ^ 2 + v₀) < 0)]
  rcases lt_or_gt_of_ne (show u₀ ≠ 0 by rintro rfl; norm_num at hu₀) with hlt | hgt
  · rw [abs_of_neg hlt] at hu₀ hh; rw [Real.sign_of_neg hlt, eeSeq_succ, eeSeq_zero]
    have h1 := hov hu₀ (by simpa only [neg_sq] using hh); rw [eeStep_neg] at h1; linarith
  · rw [abs_of_pos hgt] at hu₀ hh; rw [Real.sign_of_pos hgt, one_mul, eeSeq_succ, eeSeq_zero]
    exact hov hu₀ hh

/-! ### 4. Explicit Euler discrete energy stability -/

private lemma eeStep_energy_le {v : ℝ} (hε : 0 < ε) (hh : 0 < h) (hv : 0 ≤ v)
    (hw : 0 ≤ eeStep ε h v) (hp : 0 ≤ (v ^ 2 - 1) * ((eeStep ε h v) ^ 2 - 1)) :
    energy ε (eeStep ε h v) ≤ energy ε v := by
  have hid := ee_energy_identity hε.ne' h v
  have hfac : h / (4 * ε ^ 4) * reaction v * (eeStep ε h v + v) *
      ((eeStep ε h v) ^ 2 + v ^ 2 - 2) = h / (4 * ε ^ 4) * (v * (eeStep ε h v + v)) *
        ((v ^ 2 - 1) * ((eeStep ε h v) ^ 2 - 1) + (v ^ 2 - 1) ^ 2) := by rw [reaction_apply]; ring
  linarith [hfac ▸ mul_nonneg (mul_nonneg (div_nonneg hh.le (by positivity))
    (mul_nonneg hv (by linarith))) (add_nonneg hp (sq_nonneg (v ^ 2 - 1)))]
/-- Conditional original-energy stability of `eeSeq` when $h \in (0, h^*(u_0, \varepsilon)]$. -/
theorem ee_isEnergyStable (hε : 0 < ε) (u₀ : ℝ) (hh : h ∈ Set.Ioc 0 (eeThreshold ε u₀)) :
    IsEnergyStable ε (eeSeq ε h u₀) := by
  by_cases hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)
  · exact funext (eeSeq_eq_sign_of_mem_all ε h hu₀) ▸
      isEnergyStable_iff_forall_le.mpr fun _ ↦ le_rfl
  · have hpos : ∀ {v₀ : ℝ}, 1 < v₀ ∨ v₀ ∈ Set.Ioo 0 1 →
        h ∈ Set.Ioc 0 (eeThreshold ε v₀) → IsEnergyStable ε (eeSeq ε h v₀) := by
      rintro v₀ (hv_gt | hv_in) hhv <;> rw [isEnergyStable_iff_forall_le] <;> intro n
      · have h0 := (eeSeq_inv_gt hε hv_gt hhv n).1.1
        have h1 := (eeSeq_inv_gt hε hv_gt hhv (n + 1)).1.1; rw [eeSeq_succ] at h1 ⊢
        exact eeStep_energy_le hε hhv.1 (by linarith) (by linarith)
          (mul_nonneg (by nlinarith) (by nlinarith))
      · have h0 := (eeSeq_inv_Ioo hε hv_in hhv n).1
        have h1 := (eeSeq_inv_Ioo hε hv_in hhv (n + 1)).1
        have hv0 := hv_in.1.le.trans h0.1; have hw0 := hv_in.1.le.trans h1.1; have hw1 := h1.2
        rw [eeSeq_succ] at hw0 hw1 ⊢
        exact eeStep_energy_le hε hhv.1 hv0 hw0
          (mul_nonneg_of_nonpos_of_nonpos (by nlinarith [h0.2]) (by nlinarith))
    refine (trichotomy_of_notMem_equilibria hu₀).elim (fun hp ↦ hpos hp hh) fun hn ↦ ?_
    have heq : (fun n ↦ -eeSeq ε h (-u₀) n) = eeSeq ε h u₀ := funext fun n ↦ by
      rw [eeSeq_neg, neg_neg]
    exact heq ▸ (hpos hn (by rwa [eeThreshold_neg])).neg
/-- Relational form of discrete energy stability for `IsEESol`. -/
theorem isEESol_isEnergyStable {u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε)
    (hh : h ∈ Set.Ioc 0 (eeThreshold ε u₀)) (hsol : IsEESol ε h u₀ u) : IsEnergyStable ε u :=
  (isEESol_iff_eq_eeSeq hε hh.1).mp hsol ▸ ee_isEnergyStable hε u₀ hh
end ExplicitEulerAnalysis

/-! ### 5. Implicit Euler scheme, monotone cubic solvability, and asymptotic stability -/

/-- One-step residual $(u_n - u_{n-1}) / h + f(u_n) / \varepsilon^2$ of implicit Euler. -/
noncomputable def ieResidual (ε h uPrev uNext : ℝ) : ℝ :=
  (uNext - uPrev) / h + reaction uNext / ε ^ 2
theorem ieResidual_def :
    ieResidual = fun ε h uPrev uNext ↦ (uNext - uPrev) / h + reaction uNext / ε ^ 2 := by rfl
@[simp low, grind =] theorem ieResidual_apply (ε h x y : ℝ) :
    ieResidual ε h x y = (y - x) / h + reaction y / ε ^ 2 := by rfl
/-- Relational solution predicate for the implicit Euler scheme starting from $u(0) = u_0$. -/
def IsIESol (ε h u₀ : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → ieResidual ε h (u (n - 1)) (u n) = 0
theorem isIESol_def (ε h u₀ : ℝ) (u : ℕ → ℝ) :
    IsIESol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → ieResidual ε h (u (n - 1)) (u n) = 0 := by rfl
@[simp, grind =] theorem isIESol_iff {ε h u₀ : ℝ} {u : ℕ → ℝ} :
    IsIESol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → ieResidual ε h (u (n - 1)) (u n) = 0 := by rfl
/-- Forward-index characterization of `IsIESol`. -/
theorem isIESol_iff_succ {ε h u₀ : ℝ} {u : ℕ → ℝ} :
    IsIESol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, ieResidual ε h (u n) (u (n + 1)) = 0 :=
  isIESol_iff.trans
    (and_congr_right' (forall_pos_iff_succ fun a b ↦ ieResidual ε h (u a) (u b) = 0))
/-- Critical step-size threshold $h^*(\varepsilon) = \varepsilon^2$ for implicit Euler. -/
def ieThreshold (ε : ℝ) : ℝ := ε ^ 2
theorem ieThreshold_def : ieThreshold = fun ε ↦ ε ^ 2 := by rfl
@[simp low, grind =] theorem ieThreshold_apply (ε : ℝ) : ieThreshold ε = ε ^ 2 := by rfl

section ImplicitEulerAnalysis
variable {ε h : ℝ}
/-- Cubic polynomial form of the implicit Euler step equation for $\varepsilon, h > 0$. -/
theorem ieResidual_eq_zero_iff_evalCubic {x y : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    ieResidual ε h x y = 0 ↔ Polynomial.evalCubic (h / ε ^ 2) 0 (1 - h / ε ^ 2) (-x) y = 0 := by
  have hε_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'; have hh_ne : h ≠ 0 := hh.ne'
  have hrel : Polynomial.evalCubic (h / ε ^ 2) 0 (1 - h / ε ^ 2) (-x) y =
      h * ieResidual ε h x y := by
    rw [Polynomial.evalCubic_apply, ieResidual_apply, reaction_apply]; field_simp; ring
  rw [hrel, mul_eq_zero]; exact ⟨Or.inr, fun h0 ↦ h0.resolve_left hh_ne⟩
private lemma ie_disc_nonneg (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2) :
    (0 : ℝ) ^ 2 ≤ 3 * (h / ε ^ 2) * (1 - h / ε ^ 2) := by
  nlinarith [(div_le_one (sq_pos_of_pos hε)).mpr hh_le, div_pos hh_pos (sq_pos_of_pos hε)]
/-- Unique one-step solvability of the implicit Euler scheme when $0 < h \le \varepsilon^2$. -/
theorem ie_existsUnique_step (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2) (uPrev : ℝ) :
    ∃! uNext : ℝ, ieResidual ε h uPrev uNext = 0 :=
  (existsUnique_congr fun _ ↦ ieResidual_eq_zero_iff_evalCubic hε hh_pos).mpr
    (Polynomial.existsUnique_evalCubic_eq_zero (div_pos hh_pos (sq_pos_of_pos hε))
      (ie_disc_nonneg hε hh_pos hh_le) (-uPrev))
/-- Non-uniqueness of the implicit Euler step equation when $h > \varepsilon^2$. -/
theorem ie_not_unique_of_gt_sq (hε : 0 < ε) (hh_gt : ε ^ 2 < h) :
    (∃ uPrev y₁ y₂ y₃ : ℝ, y₁ < y₂ ∧ y₂ < y₃ ∧
      ieResidual ε h uPrev y₁ = 0 ∧ ieResidual ε h uPrev y₂ = 0 ∧ ieResidual ε h uPrev y₃ = 0) ∧
      ¬ ∀ uPrev : ℝ, ∃! uNext : ℝ, ieResidual ε h uPrev uNext = 0 := by
  have hh_pos : 0 < h := (sq_pos_of_pos hε).trans hh_gt
  have hgt1 : 1 < h / ε ^ 2 := (one_lt_div (sq_pos_of_pos hε)).mpr hh_gt
  obtain ⟨d, y₁, y₂, y₃, h12, h23, hr1, hr2, hr3⟩ :=
    Polynomial.exists_three_roots_evalCubic_of_lt (b := 0) (c := 1 - h / ε ^ 2)
      (div_pos hh_pos (sq_pos_of_pos hε)) (by nlinarith)
  have hsol : ∀ {y : ℝ},
      Polynomial.evalCubic (h / ε ^ 2) 0 (1 - h / ε ^ 2) d y = 0 → ieResidual ε h (-d) y = 0 :=
    fun hy ↦ by rwa [ieResidual_eq_zero_iff_evalCubic hε hh_pos, neg_neg]
  refine ⟨⟨-d, y₁, y₂, y₃, h12, h23, hsol hr1, hsol hr2, hsol hr3⟩, fun hall ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := hall (-d)
  exact h12.ne ((huniq y₁ (hsol hr1)).trans (huniq y₂ (hsol hr2)).symm)
/-- Implicit Euler update map via `Polynomial.monotoneCubicRoot` for $0 < h \le \varepsilon^2$. -/
noncomputable def ieStep (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2) (uPrev : ℝ) : ℝ :=
  Polynomial.monotoneCubicRoot (b := 0) (c := 1 - h / ε ^ 2) (div_pos hh_pos (sq_pos_of_pos hε))
    (ie_disc_nonneg hε hh_pos hh_le) (-uPrev)
private lemma ieStep_def (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2) (uPrev : ℝ) :
    ieStep hε hh_pos hh_le uPrev = Polynomial.monotoneCubicRoot (b := 0) (c := 1 - h / ε ^ 2)
      (div_pos hh_pos (sq_pos_of_pos hε)) (ie_disc_nonneg hε hh_pos hh_le) (-uPrev) := by rfl
/-- Characterization of `ieStep` via the depressed monotone cubic equation. -/
theorem ieStep_eq_iff (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2) {x y : ℝ} :
    ieStep hε hh_pos hh_le x = y ↔
      Polynomial.evalCubic (h / ε ^ 2) 0 (1 - h / ε ^ 2) (-x) y = 0 := by
  rw [ieStep_def, Polynomial.monotoneCubicRoot_eq_iff]
/-- For $0 < h \le \varepsilon^2$, `ieResidual` vanishes iff $u_{\mathrm{next}}$ is `ieStep`. -/
theorem ieResidual_eq_zero_iff_eq_ieStep (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2)
    {x y : ℝ} : ieResidual ε h x y = 0 ↔ y = ieStep hε hh_pos hh_le x := by
  rw [ieResidual_eq_zero_iff_evalCubic hε hh_pos, ← ieStep_eq_iff hε hh_pos hh_le, eq_comm]
@[simp] theorem ieStep_neg (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2) (u : ℝ) :
    ieStep hε hh_pos hh_le (-u) = -ieStep hε hh_pos hh_le u := by
  rw [ieStep_def, ieStep_def, ← Polynomial.monotoneCubicRoot_neg_of_zero_sq, neg_neg]
/-- Recursive trajectory $(u_n)_{n \in \mathbb{N}}$ generated by iterating `ieStep` from $u_0$. -/
noncomputable def ieSeq (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2) (u₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | n + 1 => ieStep hε hh_pos hh_le (ieSeq hε hh_pos hh_le u₀ n)
@[simp] theorem ieSeq_zero (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2) (u₀ : ℝ) :
    ieSeq hε hh_pos hh_le u₀ 0 = u₀ := by rfl
@[simp] theorem ieSeq_succ (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2) (u₀ : ℝ) (n : ℕ) :
    ieSeq hε hh_pos hh_le u₀ (n + 1) =
      ieStep hε hh_pos hh_le (ieSeq hε hh_pos hh_le u₀ n) := by rfl
@[simp] theorem ieSeq_neg (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2) (u₀ : ℝ) (n : ℕ) :
    ieSeq hε hh_pos hh_le (-u₀) n = -ieSeq hε hh_pos hh_le u₀ n := by
  induction n with | zero => rfl | succ k ih => rw [ieSeq_succ, ieSeq_succ, ih, ieStep_neg]
/-- For $0 < h \le \varepsilon^2$, `IsIESol` holds iff $u$ equals `ieSeq`. -/
theorem isIESol_iff_eq_ieSeq {u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε) (hh_pos : 0 < h)
    (hh_le : h ≤ ε ^ 2) : IsIESol ε h u₀ u ↔ u = ieSeq hε hh_pos hh_le u₀ :=
  isIESol_iff_succ.trans (sol_iff_eq_seq (fun a b ↦ ieResidual ε h a b = 0)
    (ieStep hε hh_pos hh_le) u₀ u (ieSeq hε hh_pos hh_le u₀)
    (fun _ _ ↦ ieResidual_eq_zero_iff_eq_ieStep hε hh_pos hh_le) rfl
    (ieSeq_succ hε hh_pos hh_le u₀))
/-- Unique trajectory solvability of the implicit Euler scheme when $0 < h \le \varepsilon^2$. -/
theorem existsUnique_isIESol (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2) (u₀ : ℝ) :
    ∃! u : ℕ → ℝ, IsIESol ε h u₀ u :=
  ⟨ieSeq hε hh_pos hh_le u₀, (isIESol_iff_eq_ieSeq hε hh_pos hh_le).mpr rfl,
    fun _ hu ↦ (isIESol_iff_eq_ieSeq hε hh_pos hh_le).mp hu⟩
/-- Strict positivity of `ieThreshold ε` for $\varepsilon > 0$. -/
theorem ieThreshold_pos (hε : 0 < ε) : 0 < ieThreshold ε := ieThreshold_apply ε ▸ sq_pos_of_pos hε
/-- Uniformity of `ieThreshold` across all initial values $u_0 \in \mathbb{R}$. -/
theorem sInf_const_ieThreshold (hε : 0 < ε) :
    sInf (Set.range fun _ : ℝ ↦ ieThreshold ε) = ieThreshold ε ∧ 0 < ieThreshold ε := by
  rw [Set.range_const, csInf_singleton]; exact ⟨rfl, ieThreshold_pos hε⟩
private lemma ieSeq_eq_sign_of_mem_all (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2)
    {u₀ : ℝ} (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)) (n : ℕ) :
    ieSeq hε hh_pos hh_le u₀ n = Real.sign u₀ := by
  have ho : ieStep hε hh_pos hh_le 1 = 1 := by
    rw [ieStep_eq_iff, Polynomial.evalCubic_apply]; ring
  exact seq_eq_sign_of_fixed (ieSeq_zero hε hh_pos hh_le) (ieSeq_succ hε hh_pos hh_le)
    (by rw [ieStep_def, neg_zero, Polynomial.monotoneCubicRoot_zero_of_zero_sq]) ho
    (by rw [show (-1 : ℝ) = -(1 : ℝ) by ring, ieStep_neg, ho]) hu₀ n
/-- At any equilibrium $u_0 \in \{0, 1, -1\}$, `ieSeq` equals $\mathrm{sign}(u_0)$ ($n \ge 1$). -/
theorem ieSeq_eq_sign_of_mem_equilibria (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2)
    {u₀ : ℝ} (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    ieSeq hε hh_pos hh_le u₀ n = Real.sign u₀ :=
  Nat.le_induction (ieSeq_eq_sign_of_mem_all hε hh_pos hh_le hu₀ 1)
    (fun k _ _ ↦ ieSeq_eq_sign_of_mem_all hε hh_pos hh_le hu₀ (k + 1)) n hn
/-- Relational equilibrium stationarity for `IsIESol` when $h \in (0, h^*(\varepsilon)]$. -/
theorem isIESol_eq_sign_of_mem_equilibria {u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε)
    (hh : h ∈ Set.Ioc 0 (ieThreshold ε)) (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ))
    (hsol : IsIESol ε h u₀ u) {n : ℕ} (hn : 1 ≤ n) : u n = Real.sign u₀ :=
  (isIESol_iff_eq_ieSeq hε hh.1 (ieThreshold_apply ε ▸ hh.2)).mp hsol ▸
    ieSeq_eq_sign_of_mem_equilibria hε hh.1 (ieThreshold_apply ε ▸ hh.2) hu₀ hn
private lemma ieSeq_inv_gt {u₀ : ℝ} (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2)
    (hu₀ : 1 < u₀) (n : ℕ) : 1 < ieSeq hε hh_pos hh_le u₀ n ∧
      ieSeq hε hh_pos hh_le u₀ (n + 1) < ieSeq hε hh_pos hh_le u₀ n :=
  step_inv (1 < ·) (fun a b ↦ b < a) hu₀ (ieSeq_succ hε hh_pos hh_le u₀) (fun v hv ↦ ⟨by
    rw [ieStep_def, Polynomial.lt_monotoneCubicRoot_iff, Polynomial.evalCubic_apply]; linarith, by
    rw [ieStep_def, Polynomial.monotoneCubicRoot_lt_iff, Polynomial.evalCubic_apply]
    have hr := mul_pos (div_pos hh_pos (sq_pos_of_pos hε)) (reaction_pos_of_one_lt hv)
    rw [reaction_apply] at hr; linarith⟩) n
private lemma ieSeq_inv_Ioo {u₀ : ℝ} (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2)
    (hu₀ : u₀ ∈ Set.Ioo 0 1) (n : ℕ) : ieSeq hε hh_pos hh_le u₀ n ∈ Set.Ioo 0 1 ∧
      ieSeq hε hh_pos hh_le u₀ n < ieSeq hε hh_pos hh_le u₀ (n + 1) :=
  step_inv (· ∈ Set.Ioo 0 1) (· < ·) hu₀ (ieSeq_succ hε hh_pos hh_le u₀) (fun v hv ↦ by
    have h1 : v < ieStep hε hh_pos hh_le v := by
      rw [ieStep_def, Polynomial.lt_monotoneCubicRoot_iff, Polynomial.evalCubic_apply]
      have hr := mul_neg_of_pos_of_neg (div_pos hh_pos (sq_pos_of_pos hε))
        (reaction_neg_of_mem_Ioo hv)
      rw [reaction_apply] at hr; linarith
    refine ⟨⟨hv.1.trans h1, ?_⟩, h1⟩
    rw [ieStep_def, Polynomial.monotoneCubicRoot_lt_iff, Polynomial.evalCubic_apply]
    linarith [hv.2]) n
/-- For $\varepsilon > 0$, $0 < h \le \varepsilon^2$, and $u_0 \notin \{0, 1, -1\}$, `ieSeq`
converges monotonically to $\mathrm{sign}(u_0)$. -/
theorem ie_convergesMonotonically_of_le_threshold {u₀ : ℝ} (hε : 0 < ε) (hh_pos : 0 < h)
    (hh_le : h ≤ ε ^ 2) (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ)) :
    ConvergesMonotonicallyToSteadyState u₀ (ieSeq hε hh_pos hh_le u₀) :=
  converges_of_pos_step hε (ieResidual ε h) (ieSeq hε hh_pos hh_le) hu₀
    (((continuous_snd.sub continuous_fst).div_const h).add
      ((continuous_reaction.comp continuous_snd).div_const (ε ^ 2)))
    (fun L ↦ by rw [ieResidual_apply, sub_self, zero_div, zero_add])
    (fun _ _ ↦ (ieResidual_eq_zero_iff_eq_ieStep hε hh_pos hh_le).mpr rfl)
    (ieSeq_zero hε hh_pos hh_le) (ieSeq_neg hε hh_pos hh_le)
    (fun _ hv _ n ↦ ⟨(ieSeq_inv_gt hε hh_pos hh_le hv n).1.le,
      (ieSeq_inv_gt hε hh_pos hh_le hv n).2.le⟩)
    fun _ hv _ n ↦ ⟨(ieSeq_inv_Ioo hε hh_pos hh_le hv n).1.2.le,
      (ieSeq_inv_Ioo hε hh_pos hh_le hv n).2.le⟩
/-- Relational form of monotone steady-state convergence for `IsIESol`. -/
theorem isIESol_convergesMonotonically_of_le_threshold {u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε)
    (hh : h ∈ Set.Ioc 0 (ieThreshold ε)) (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ))
    (hsol : IsIESol ε h u₀ u) : ConvergesMonotonicallyToSteadyState u₀ u :=
  (isIESol_iff_eq_ieSeq hε hh.1 (ieThreshold_apply ε ▸ hh.2)).mp hsol ▸
    ie_convergesMonotonically_of_le_threshold hε hh.1 (ieThreshold_apply ε ▸ hh.2) hu₀
/-- Uniform asymptotic stability of implicit Euler across all $u_0 \in \mathbb{R}$ when
$h \in (0, h^*(\varepsilon)]$. -/
theorem ie_asymptotic_stability (hε : 0 < ε) (hh : h ∈ Set.Ioc 0 (ieThreshold ε))
    (u₀ : ℝ) {u : ℕ → ℝ} (hsol : IsIESol ε h u₀ u) :
    (u₀ ∈ ({0, 1, -1} : Set ℝ) → ∀ n : ℕ, 1 ≤ n → u n = Real.sign u₀) ∧
      ConvergesMonotonicallyToSteadyState u₀ u := by
  refine ⟨fun hu₀ _ hn ↦ isIESol_eq_sign_of_mem_equilibria hε hh hu₀ hsol hn, ?_⟩
  by_cases hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)
  · have hh_le : h ≤ ε ^ 2 := ieThreshold_apply ε ▸ hh.2
    exact (isIESol_iff_eq_ieSeq hε hh.1 hh_le).mp hsol ▸
      funext (ieSeq_eq_sign_of_mem_all hε hh.1 hh_le hu₀) ▸ convergesMonotonically_const_sign u₀
  · exact isIESol_convergesMonotonically_of_le_threshold hε hh hu₀ hsol
/-- Exact one-step discrete energy dissipation identity for `ieResidual`. -/
theorem ie_energy_identity (hε : ε ≠ 0) (hh : h ≠ 0) (v w : ℝ) :
    energy ε w - energy ε v - (w - v) * ieResidual ε h v w +
      (w - v) ^ 2 * ((2 * ε ^ 2 - h) / (2 * h * ε ^ 2) +
        ((w + v) ^ 2 + 2 * w ^ 2) / (4 * ε ^ 2)) = 0 := by
  rw [energy_apply_explicit, energy_apply_explicit, ieResidual_apply, reaction_apply]
  field_simp; ring
/-- Conditional original-energy stability of any `IsIESol` trajectory when
$h \in (0, h^*(\varepsilon)]$. -/
theorem isIESol_isEnergyStable {u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε)
    (hh : h ∈ Set.Ioc 0 (ieThreshold ε)) (hsol : IsIESol ε h u₀ u) : IsEnergyStable ε u := by
  rw [isEnergyStable_iff_forall_le]; intro n
  have hid := ie_energy_identity hε.ne' hh.1.ne' (u n) (u (n + 1))
  rw [(isIESol_iff_succ.mp hsol).2 n, mul_zero, sub_zero] at hid
  have hh_le : h ≤ ε ^ 2 := ieThreshold_apply ε ▸ hh.2; have hh_pos : 0 < h := hh.1
  have h2ε : 0 ≤ 2 * ε ^ 2 - h := by nlinarith [sq_pos_of_pos hε]
  linarith [show 0 ≤ (u (n + 1) - u n) ^ 2 * ((2 * ε ^ 2 - h) / (2 * h * ε ^ 2) +
    ((u (n + 1) + u n) ^ 2 + 2 * u (n + 1) ^ 2) / (4 * ε ^ 2)) by positivity]
/-- Conditional original-energy stability of `ieSeq` when $0 < h \le \varepsilon^2$. -/
theorem ie_isEnergyStable (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ ε ^ 2) (u₀ : ℝ) :
    IsEnergyStable ε (ieSeq hε hh_pos hh_le u₀) :=
  isIESol_isEnergyStable hε ⟨hh_pos, by rwa [ieThreshold_apply]⟩
    ((isIESol_iff_eq_ieSeq hε hh_pos hh_le).mpr rfl)
end ImplicitEulerAnalysis

end Papers.arxiv_2411_06943
