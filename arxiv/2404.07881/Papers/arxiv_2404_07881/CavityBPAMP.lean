module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.CavitySubmatrix

/-!
# AMP State Evolution and Tree Structure of BP Messages

Formalizes Theorem `thm:amp-state` and Lemma `lem:mij-structure` (Sections 3.5–3.6,
`results-statement.tex`) of Jones and Pesenti, *"Fourier Analysis of Iterative Algorithms"*
(`arXiv:2404.07881`):

- **Section 1 (`thm:amp-state`)**: `ampState`, `isGaussianState_ampState_succ`, `ampState_cov`,
  `amp_state_evolution` (`HasAsymptoticState (ampW f t) (ampState f t)`), and
  `bpW_hasAsymptoticState` / `ampOutput_hasAsymptoticState` / `bpOutput_hasAsymptoticState`.
- **Section 2 (`lem:mij-structure`)**: `submatrixDel`, `cavityTreeEval`,
  `cavityDiagramEqInf_of_vectorDiagramEqInf`, and `bpMsg_tree_structure`
  ($m^t_{i \to j} \simeq_\infty$ a linear combination of rooted trees hanging off $i$ with nothing
  attached to $j$).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Polynomial
open scoped ENNReal NNReal Topology BigOperators Matrix

namespace Papers.arxiv_2404_07881

/-! ### Section 1: AMP State Evolution (`thm:amp-state`) -/

/-- The asymptotic state $W_t \in \Omega$ of the AMP iterates (`eq:amp-asymp`, `thm:amp-state`):
$W_0 = 1$ and $W_{t + 1} = f_t(W_0, \dots, W_t)^+$. -/
@[expose] noncomputable def ampState
    (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) : ℕ → OmegaSpace
  | 0 => 1
  | t + 1 => plusOp (MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampState f r.1) (f t))

/-- The asymptotic state of the BP cavity message $m^t_{i \to j}$ and AMP iterate
$f_t(w^0_i, \dots, w^t_i)$: $F_t = f_t(W_0, \dots, W_t) \in \Omega$. -/
@[expose] noncomputable def bpMsgState
    (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) : OmegaSpace :=
  MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampState f r.1) (f t)

theorem bpMsgState_eq (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) :
    bpMsgState f t = MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampState f r.1) (f t) := rfl

@[simp] theorem ampState_zero (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) :
    ampState f 0 = 1 := by
  rw [ampState]

@[simp] theorem ampState_succ (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) :
    ampState f (t + 1) = plusOp (bpMsgState f t) := by
  rw [ampState]; rfl

theorem isGaussianState_ampState_succ
    (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) :
    IsGaussianState (ampState f (t + 1)) := by
  rw [ampState_succ]
  exact isGaussianState_plusOp _

/-- **Covariance identity in `thm:amp-state`**:
$\mathbb{E}_\Omega[W_{s + 1} W_{t + 1}] =
\mathbb{E}_\Omega[f_s(W_0, \dots, W_s) f_t(W_0, \dots, W_t)]$. -/
theorem ampState_cov (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (s t : ℕ) :
    E_Omega (ampState f (s + 1) * ampState f (t + 1)) =
      E_Omega (bpMsgState f s * bpMsgState f t) := by
  rw [ampState_succ, ampState_succ]
  exact E_Omega_plusOp_mul_plusOp _ _

/-- Extension of `minusOp_aeval_gaussian` (`lem:taylor-expand`) allowing the $0$-th input to be
the constant state $W_0 = 1$. -/
theorem minusOp_aeval_one_and_gaussian {t : ℕ} (W : Fin (t + 1) → OmegaSpace)
    (hW0 : W 0 = 1) (hW : ∀ s : Fin t, IsGaussianState (W s.succ))
    (p : MvPolynomial (Fin (t + 1)) ℝ) :
    minusOp (MvPolynomial.aeval W p) =
      ∑ s : Fin t,
        E_Omega (MvPolynomial.aeval W (MvPolynomial.pderiv s.succ p)) • minusOp (W s.succ) := by
  let spec : MvPolynomial (Fin (t + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin t) ℝ :=
    MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin t) ℝ) MvPolynomial.X)
  let W' : Fin t → OmegaSpace := fun s ↦ W s.succ
  have haeval_spec : ∀ q : MvPolynomial (Fin (t + 1)) ℝ,
      MvPolynomial.aeval W' (spec q) = MvPolynomial.aeval W q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [spec]
    | add a b ha hb => simp [ha, hb]
    | mul_X a r ha =>
      simp only [map_mul, MvPolynomial.aeval_X, spec] at ha ⊢
      refine Fin.cases ?_ ?_ r
      · simp [hW0, ha]
      · intro s; simp [W', ha]
  have hpderiv_spec : ∀ (s : Fin t) (q : MvPolynomial (Fin (t + 1)) ℝ),
      MvPolynomial.pderiv s (spec q) = spec (MvPolynomial.pderiv s.succ q) := by
    intro s q
    induction q using MvPolynomial.induction_on with
    | C c => simp [spec]
    | add a b ha hb => simp [ha, hb]
    | mul_X a r ha =>
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, ha, spec, MvPolynomial.aeval_X,
        MvPolynomial.pderiv_X, map_add]
      refine Fin.cases ?_ ?_ r
      · simp
      · intro r'
        simp only [Fin.cases_succ, MvPolynomial.pderiv_X]
        by_cases hsr : r' = s
        · subst hsr; simp
        · have hne : r'.succ ≠ s.succ := fun h ↦ hsr (Fin.succ_injective _ h)
          simp [Pi.single_eq_of_ne hsr, Pi.single_eq_of_ne hne]
  rw [← haeval_spec p, minusOp_aeval_gaussian W' hW (spec p)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hpderiv_spec s p, haeval_spec]

/-- **Theorem `thm:amp-state`**: for every $t \ge 0$, the AMP iterate $w^t$ has asymptotic state
$W_t = \mathrm{ampState}\, f\, t$. -/
theorem amp_state_evolution (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) :
    ∀ t : ℕ, HasAsymptoticState (ampW f t) (ampState f t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      have h0 : ampW f 0 = fun _ _ _ ↦ 1 := by funext n A i; exact ampW_zero f n A i
      rw [ampState_zero, h0]
      exact hasAsymptoticState_one
    | succ t =>
      have hih : ∀ r : Fin (t + 1), HasAsymptoticState (ampW f r.1) (ampState f r.1) :=
        fun r ↦ ih r.1 (by omega)
      have hft : HasAsymptoticState
          (fun n A i ↦ MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampW f r.1 n A i) (f t))
          (bpMsgState f t) :=
        hasAsymptoticState_mvPolynomial hih (f t)
      have hAft : HasAsymptoticState
          (fun n A i ↦ ∑ k : Fin n, A i k *
            MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampW f r.1 n A k) (f t))
          (plusOp (bpMsgState f t) + minusOp (bpMsgState f t)) :=
        hasAsymptoticState_matMul hft
      have hons : ∀ s : Fin t, HasAsymptoticState
          (fun n A i ↦ onsagerCoeff f t s (fun r ↦ ampW f r.1) n A *
            MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1))
          (E_Omega (MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampState f r.1)
            (MvPolynomial.pderiv s.succ (f t))) • bpMsgState f s.1) := by
        intro s
        have hpd : HasAsymptoticState
            (fun n A i ↦ MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampW f r.1 n A i)
              (MvPolynomial.pderiv s.succ (f t)))
            (MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampState f r.1)
              (MvPolynomial.pderiv s.succ (f t))) :=
          hasAsymptoticState_mvPolynomial hih (MvPolynomial.pderiv s.succ (f t))
        have hb_eq : ScalarDiagramEqInf (onsagerCoeff f t s (fun r ↦ ampW f r.1))
            (fun _ _ ↦ E_Omega (MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampState f r.1)
              (MvPolynomial.pderiv s.succ (f t)))) :=
          empiricalExpectation_eqInf hpd
        have hfs : HasAsymptoticState
            (fun n A i ↦ MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1))
            (bpMsgState f s.1) :=
          hasAsymptoticState_mvPolynomial (fun r ↦ ih r.1 (by omega)) (f s.1)
        have hfs_ord := IsOrderAtMostOneVectorExpr.of_hasAsymptoticState hfs
        have hc_ord : IsOrderAtMostOneScalarExpr (fun _ _ ↦
            E_Omega (MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampState f r.1)
              (MvPolynomial.pderiv s.succ (f t)))) :=
          IsOrderAtMostOneScalarExpr.const _
        have hmul := vectorDiagramEqInf_mul_scalar (VectorDiagramEqInf.refl _) hb_eq hfs_ord hc_ord
        have hL : (fun n A i ↦
            MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1) *
              onsagerCoeff f t s (fun r ↦ ampW f r.1) n A) =
            fun n A i ↦ onsagerCoeff f t s (fun r ↦ ampW f r.1) n A *
              MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1) := by
          funext n A i; ring
        have hR : (fun n A i ↦
            MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1) *
              E_Omega (MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampState f r.1)
                (MvPolynomial.pderiv s.succ (f t)))) =
            fun n A i ↦
              E_Omega (MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampState f r.1)
                (MvPolynomial.pderiv s.succ (f t))) *
              MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1) := by
          funext n A i; ring
        rw [hL, hR] at hmul
        exact hasAsymptoticState_of_eqInf hmul (hasAsymptoticState_smul _ hfs)
      have hons_sum := hasAsymptoticState_sum (Finset.univ : Finset (Fin t)) (fun s _ ↦ hons s)
      have hsub := hasAsymptoticState_sub hAft hons_sum
      have hcancel : minusOp (bpMsgState f t) =
          ∑ s : Fin t,
            E_Omega (MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampState f r.1)
              (MvPolynomial.pderiv s.succ (f t))) • bpMsgState f s.1 := by
        have h1 := minusOp_aeval_one_and_gaussian (fun r : Fin (t + 1) ↦ ampState f r.1)
          (ampState_zero f) (fun s ↦ isGaussianState_ampState_succ f s.1) (f t)
        rw [bpMsgState, h1]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        rw [Fin.val_succ, ampState_succ]
        exact minusOp_plusOp (bpMsgState f s.1)
      have hstate_eq : (plusOp (bpMsgState f t) + minusOp (bpMsgState f t)) -
          ∑ s : Fin t,
            E_Omega (MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampState f r.1)
              (MvPolynomial.pderiv s.succ (f t))) • bpMsgState f s.1 =
          ampState f (t + 1) := by
        rw [← hcancel, add_sub_cancel_right, ampState_succ]
      rw [hstate_eq] at hsub
      have hsucc : ampW f (t + 1) = fun n A i ↦
          (∑ k : Fin n, A i k * MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampW f r.1 n A k) (f t)) -
          ∑ s : Fin t,
            onsagerCoeff f t s (fun r ↦ ampW f r.1) n A *
              MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1) := by
        funext n A i; exact ampW_succ f t n A i
      rw [hsucc]
      exact hsub

/-- BP vector iterates $w^{t, \mathrm{BP}}$ share the same asymptotic state $W_t$ as AMP. -/
theorem bpW_hasAsymptoticState (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) :
    HasAsymptoticState (bpW f t) (ampState f t) :=
  hasAsymptoticState_of_eqInf (bpW_eqInf_ampW f t).1 (amp_state_evolution f t)

/-- AMP output $m^{t, \mathrm{AMP}}_i = \widetilde{f}_t(w^0_i, \dots, w^t_i)$ has asymptotic state
$\widetilde{f}_t(W_0, \dots, W_t)$. -/
theorem ampOutput_hasAsymptoticState
    (f fTilde : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) :
    HasAsymptoticState (ampOutput f fTilde t)
      (MvPolynomial.aeval (fun s : Fin (t + 1) ↦ ampState f s.1) (fTilde t)) :=
  hasAsymptoticState_mvPolynomial (fun s ↦ amp_state_evolution f s.1) (fTilde t)

/-- BP output $m^{t, \mathrm{BP}}_i$ has asymptotic state $\widetilde{f}_t(W_0, \dots, W_t)$. -/
theorem bpOutput_hasAsymptoticState
    (f fTilde : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) :
    HasAsymptoticState (bpOutput f fTilde t)
      (MvPolynomial.aeval (fun s : Fin (t + 1) ↦ ampState f s.1) (fTilde t)) :=
  hasAsymptoticState_of_eqInf (bp_amp_equivalence f fTilde t)
    (ampOutput_hasAsymptoticState f fTilde t)

/-! ### Section 2: Cavity Submatrix Identity and Tree Structure (`lem:mij-structure`) -/

private theorem fin_val_one_of_add_two (k : ℕ) : (1 : Fin (k + 2)).1 = 1 := by
  simp

private theorem nbStepForward_ofVectorDiagram_eq (α : VectorDiagram) :
    (CavityDiagram.ofVectorDiagram α).nbStepForward =
      CavityDiagram.ofVectorDiagram α.extendRoot := by
  cases α with
  | mk k e1 e2 hno =>
    let lift : Fin (k + 1) → Fin (k + 2) :=
      fun v ↦ if v.1 = 0 then 0 else ⟨v.1 + 1, by omega⟩
    let embed : Fin (k + 2) → Fin (k + 3) :=
      fun u ↦ if u.1 = 0 then ⟨2, by omega⟩ else if u.1 = 1 then 0 else ⟨u.1 + 1, by omega⟩
    let lift' : Fin (k + 2) → Fin (k + 3) :=
      fun v ↦ if v.1 = 0 then 0 else ⟨v.1 + 1, by omega⟩
    have hcomp : ∀ v : Fin (k + 1), embed (lift v) = lift' v.succ := by
      intro v
      ext
      dsimp only [embed, lift, lift']
      by_cases hv : v.1 = 0
      · simp [hv]
      · have h1 : (⟨v.1 + 1, by omega⟩ : Fin (k + 2)).1 ≠ 0 := by dsimp only; omega
        have h2 : (⟨v.1 + 1, by omega⟩ : Fin (k + 2)).1 ≠ 1 := by dsimp only; omega
        have h3 : v.succ.1 ≠ 0 := by simp
        rw [ite_eq_right hv, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        simp
    have hmk : ∀ (a b : CavityDiagram), a.numNonRoot = b.numNonRoot →
        HEq a.edges1 b.edges1 → HEq a.edges2 b.edges2 → a = b := by
      rintro ⟨n1, a1, a2, _⟩ ⟨n2, b1, b2, _⟩ rfl h1 h2
      cases eq_of_heq h1; cases eq_of_heq h2; rfl
    refine hmk _ _ rfl (heq_of_eq ?_) (heq_of_eq ?_)
    · change s(0, ⟨2, by omega⟩) ::ₘ (e1.map (Sym2.map lift)).map (Sym2.map embed) =
        (s(0, Fin.succ 0) ::ₘ e1.map (Sym2.map Fin.succ)).map (Sym2.map lift')
      rw [Multiset.map_cons, Multiset.map_map, Multiset.map_map]
      refine congrArg₂ Multiset.cons ?_ ?_
      · rw [Sym2.map_mk]
        apply congrArg₂ (fun a b ↦ s(a, b))
        · ext; simp [lift']
        · ext; simp [lift', Fin.succ]
      · refine Multiset.map_congr rfl fun e _ ↦ ?_
        dsimp only [Function.comp_def]
        rw [Sym2.map_map, Sym2.map_map]
        exact Sym2.map_congr fun v _ ↦ hcomp v
    · change (e2.map (Sym2.map lift)).map (Sym2.map embed) =
        (e2.map (Sym2.map Fin.succ)).map (Sym2.map lift')
      rw [Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [Sym2.map_map, Sym2.map_map]
      exact Sym2.map_congr fun v _ ↦ hcomp v

private theorem nbStepCollide_ofVectorDiagram_not_rootEdge (α : VectorDiagram)
    (v : Fin α.numNonRoot) :
    s((0 : Fin (α.numNonRoot + 2)), 1) ∉
      ((CavityDiagram.ofVectorDiagram α).nbStepCollide v).allEdges := by
  let lift : Fin (α.numNonRoot + 1) → Fin (α.numNonRoot + 2) :=
    fun u ↦ if u.1 = 0 then 0 else ⟨u.1 + 1, by omega⟩
  let v' : Fin (α.numNonRoot + 2) := ⟨v.1 + 2, by omega⟩
  let perm : Equiv.Perm (Fin (α.numNonRoot + 2)) :=
    (Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1).trans (Equiv.swap 1 v')
  have h01 : (0 : Fin (α.numNonRoot + 2)) ≠ 1 := by
    intro h; have hv := congrArg Fin.val h; rw [Fin.val_zero, fin_val_one_of_add_two] at hv; omega
  have h0v' : (0 : Fin (α.numNonRoot + 2)) ≠ v' := by
    intro h; have hv := congrArg Fin.val h; simp [v'] at hv
  have h1_not_lift : ∀ u : Fin (α.numNonRoot + 1), lift u ≠ 1 := fun u h ↦ by
    have hv := congrArg Fin.val h
    rw [fin_val_one_of_add_two] at hv
    by_cases hu : u.1 = 0
    · have hu0 : u = 0 := Fin.ext hu
      subst hu0; simp [lift] at hv
    · dsimp only [lift] at hv; rw [ite_eq_right hu] at hv; dsimp only at hv; omega
  have hperm_ne0 : ∀ u : Fin (α.numNonRoot + 1), perm (lift u) ≠ 0 := by
    intro u h0
    have hperm1 : perm 1 = 0 := by
      dsimp only [perm]
      rw [Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h0v']
    exact h1_not_lift u (perm.injective (h0.trans hperm1.symm))
  intro hmem
  change s((0 : Fin (α.numNonRoot + 2)), 1) ∈
    (s(0, v') ::ₘ (α.edges1.map (Sym2.map lift)).map (Sym2.map perm)) +
      (α.edges2.map (Sym2.map lift)).map (Sym2.map perm) at hmem
  rw [Multiset.cons_add] at hmem
  rcases Multiset.mem_cons.mp hmem with hhead | htail
  · have h1mem : (1 : Fin (α.numNonRoot + 2)) ∈ s((0 : Fin (α.numNonRoot + 2)), v') := by
      rw [← hhead]; exact Sym2.mem_mk_right 0 1
    rw [Sym2.mem_iff] at h1mem
    rcases h1mem with h | h <;>
      (have hv := congrArg Fin.val h; rw [fin_val_one_of_add_two] at hv; simp [v'] at hv)
  · have h0mem : (0 : Fin (α.numNonRoot + 2)) ∈ s((0 : Fin (α.numNonRoot + 2)), 1) :=
      Sym2.mem_mk_left 0 1
    rcases Multiset.mem_add.mp htail with h1 | h2
    · obtain ⟨e, he_mem, he⟩ := Multiset.mem_map.mp h1
      obtain ⟨e₀, _, rfl⟩ := Multiset.mem_map.mp he_mem
      rw [← he, Sym2.map_map] at h0mem
      obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp h0mem
      exact hperm_ne0 u hu
    · obtain ⟨e, he_mem, he⟩ := Multiset.mem_map.mp h2
      obtain ⟨e₀, _, rfl⟩ := Multiset.mem_map.mp he_mem
      rw [← he, Sym2.map_map] at h0mem
      obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp h0mem
      exact hperm_ne0 u hu

private theorem nbStepCollide_ofVectorDiagram_combExponentCav_le (α : VectorDiagram)
    (v : Fin α.numNonRoot) :
    ((CavityDiagram.ofVectorDiagram α).nbStepCollide v).combExponentCav ≤ α.combExponent - 1 := by
  classical
  let αc := CavityDiagram.ofVectorDiagram α
  let v' : Fin (αc.numNonRoot + 2) := ⟨v.1 + 2, by
    change v.1 + 2 < α.numNonRoot + 2; omega⟩
  let perm : Equiv.Perm (Fin (αc.numNonRoot + 2)) :=
    (Equiv.swap (0 : Fin (αc.numNonRoot + 2)) 1).trans (Equiv.swap 1 v')
  have h01 : (0 : Fin (αc.numNonRoot + 2)) ≠ 1 := by
    intro h; have hv := congrArg Fin.val h; rw [Fin.val_zero, fin_val_one_of_add_two] at hv; omega
  have h0v' : (0 : Fin (αc.numNonRoot + 2)) ≠ v' := by
    intro h; have hv := congrArg Fin.val h; simp [v'] at hv
  let C : CavityDiagram :=
    { numNonRoot := αc.numNonRoot
      edges1 := s(0, v') ::ₘ αc.edges1.map (Sym2.map perm)
      edges2 := αc.edges2.map (Sym2.map perm)
      no_isolated_nonroot := (αc.nbStepCollide v).no_isolated_nonroot }
  have hall : C.allEdges = s(0, v') ::ₘ αc.allEdges.map (Sym2.map perm) := by
    dsimp only [C, CavityDiagram.allEdges_eq]
    rw [Multiset.cons_add, Multiset.map_add]
  have h0_not_map : ∀ e ∈ αc.allEdges, (0 : Fin (αc.numNonRoot + 2)) ∉ e.map perm := by
    intro e he h0
    obtain ⟨u, hu, hpu⟩ := Sym2.mem_map.mp h0
    have hperm1 : perm 1 = 0 := by
      dsimp only [perm]
      rw [Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h0v']
    have hu1 : u = 1 := perm.injective (hpu.trans hperm1.symm)
    subst hu1
    dsimp only [αc, CavityDiagram.allEdges_eq, CavityDiagram.ofVectorDiagram_edges1,
      CavityDiagram.ofVectorDiagram_edges2] at he
    rcases Multiset.mem_add.mp he with h1 | h2
    · obtain ⟨e₀, _, rfl⟩ := Multiset.mem_map.mp h1
      obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hu
      have hv := congrArg Fin.val hx; rw [fin_val_one_of_add_two] at hv
      by_cases hx0 : x.1 = 0
      · have hx0' : x = 0 := Fin.ext hx0
        subst hx0'; simp at hv
      · rw [ite_eq_right hx0] at hv; dsimp only at hv; omega
    · obtain ⟨e₀, _, rfl⟩ := Multiset.mem_map.mp h2
      obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hu
      have hv := congrArg Fin.val hx; rw [fin_val_one_of_add_two] at hv
      by_cases hx0 : x.1 = 0
      · have hx0' : x = 0 := Fin.ext hx0
        subst hx0'; simp at hv
      · rw [ite_eq_right hx0] at hv; dsimp only at hv; omega
  have hv'_not_iso : v' ∉ C.isolatedSetCav := by
    intro hv'
    have ⟨_, _, hwall⟩ := CavityDiagram.mem_isolatedSetCav.mp hv'
    have hs_mem : s((0 : Fin (αc.numNonRoot + 2)), v') ∈ C.allEdges := by
      rw [hall]; exact Multiset.mem_cons_self _ _
    rcases hwall s(0, v') hs_mem (Sym2.mem_mk_right 0 v') with hd | hc
    · rw [Sym2.mk_isDiag_iff] at hd
      have hv := congrArg Fin.val hd; simp [v'] at hv
    · have hnot : s((0 : Fin (αc.numNonRoot + 2)), v') ∉ αc.allEdges.map (Sym2.map perm) := by
        intro hm
        obtain ⟨e, he, heq⟩ := Multiset.mem_map.mp hm
        exact h0_not_map e he (heq.symm ▸ Sym2.mem_mk_left 0 v')
      rw [hall, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnot] at hc
      omega
  have hsub : C.isolatedSetCav ⊆ αc.isolatedSetCav := by
    intro w hw
    have ⟨hw0, hw1, hwall⟩ := CavityDiagram.mem_isolatedSetCav.mp hw
    have hwv : w ≠ v' := fun h ↦ hv'_not_iso (h ▸ hw)
    have hpw : perm w = w := by
      dsimp only [perm]
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hw0 hw1,
        Equiv.swap_apply_of_ne_of_ne hw1 hwv]
    refine CavityDiagram.mem_isolatedSetCav.mpr ⟨hw0, hw1, fun e he hmem ↦ ?_⟩
    have he' : e.map perm ∈ C.allEdges := by
      rw [hall]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he)
    have hmem' : w ∈ e.map perm := Sym2.mem_map.mpr ⟨w, hmem, hpw⟩
    have hne : e.map perm ≠ s(0, v') := fun hEq ↦ by
      rw [hEq, Sym2.mem_iff] at hmem'
      exact hmem'.elim hw0 hwv
    rcases hwall (e.map perm) he' hmem' with hd | hc
    · left
      induction e using Sym2.ind with | _ x y =>
      simp only [Sym2.mk_isDiag_iff] at hd ⊢
      exact perm.injective hd
    · right
      rw [hall, Multiset.count_cons_of_ne hne,
        Multiset.count_map_eq_count' _ _ (Sym2.map.injective perm.injective)] at hc
      exact hc
  have hiso : C.isolatedSetCav.card ≤ αc.isolatedSetCav.card := Finset.card_le_card hsub
  have hce_eq : (αc.numNonRoot : ℤ) - ((αc.edges1.card + 2 * αc.edges2.card : ℕ) : ℤ) +
      (αc.isolatedSetCav.card : ℤ) = α.combExponent :=
    CavityDiagram.ofVectorDiagram_combExponentCav α
  change (αc.numNonRoot : ℤ) -
      (((s(0, v') ::ₘ αc.edges1.map (Sym2.map perm)).card +
        2 * (αc.edges2.map (Sym2.map perm)).card : ℕ) : ℤ) +
      (C.isolatedSetCav.card : ℤ) ≤ α.combExponent - 1
  simp only [Multiset.card_cons, Multiset.card_map]
  omega

/-- Non-backtracking step on `cavityTreeEval X` produces `cavityTreeEval (plusOp X)` up to
`CavityDiagramEqInf`. -/
theorem cavityTreeEval_nbStep (X : OmegaSpace) :
    CavityDiagramEqInf
      (fun n A i j ↦ ∑ k ∈ Finset.univ.erase j, A i k * cavityTreeEval X n A k i)
      (cavityTreeEval (plusOp X)) := by
  classical
  have htree : ∀ τ : RootedTree,
      CavityDiagramEqInf
        (fun n A i j ↦ ∑ k ∈ Finset.univ.erase j, A i k * evalCavityRootedTree τ A k i)
        (fun _ A i j ↦ evalCavityRootedTree (extendRootEquiv τ).toRootedTree A i j) := by
    intro τ
    obtain ⟨a, ha⟩ := Quotient.exists_rep τ.1
    change FourierDiagram.mk a = τ.1 at ha
    have ha_tree : a.IsTree := by have h := τ.2; rwa [← ha] at h
    have hce0 : a.combExponent ≤ 0 := by
      have hfl0 : a.numFloatingComponents = 0 := by
        have h := τ.numFloatingComponents_eq_zero
        rwa [← ha, FourierDiagram.numFloatingComponents_mk] at h
      have hiso0 : a.numFloatingIsolatedComponents = 0 := by
        have h := τ.numFloatingIsolatedComponents_eq_zero
        rwa [← ha, FourierDiagram.numFloatingIsolatedComponents_mk] at h
      have hle := a.classify_full.1
      rw [hfl0, hiso0] at hle
      simpa using hle
    refine ⟨(List.finRange (CavityDiagram.ofVectorDiagram a).numNonRoot).map
        (fun v ↦ (fun _ ↦ 1, (CavityDiagram.ofVectorDiagram a).nbStepCollide v)), ?_, ?_⟩
    · intro u hu
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
      refine ⟨0, ⟨1, zero_le_one, fun n _ ↦ by simp⟩,
        Or.inl ⟨nbStepCollide_ofVectorDiagram_not_rootEdge a v, ?_⟩⟩
      have hle := nbStepCollide_ofVectorDiagram_combExponentCav_le a v
      change ((CavityDiagram.ofVectorDiagram a).nbStepCollide v).combExponentCav ≤ (0 : ℕ) - 1
      omega
    · intro n _ A hA i j hij
      have hτ : τ = ⟨FourierDiagram.mk a, ha_tree⟩ := Subtype.ext ha.symm
      have hext : (extendRootEquiv τ).toRootedTree =
          ⟨FourierDiagram.mk a.extendRoot,
            (VectorDiagram.extendRoot_isTree_iff a).mpr ha_tree⟩ := by
        apply Subtype.ext
        change (extendRootEquiv τ).1 = FourierDiagram.mk a.extendRoot
        rw [extendRootEquiv_val, ← ha]; rfl
      have hsum_erase : ∑ k ∈ Finset.univ.erase j, A i k * evalCavityRootedTree τ A k i =
          ∑ k ∈ Finset.univ.erase j,
            A i k * (CavityDiagram.ofVectorDiagram a).evalCavity A k i := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki
          have hself1 : evalCavityRootedTree τ A k k = 0 := by simp [evalCavityRootedTree_eq]
          have hself2 : (CavityDiagram.ofVectorDiagram a).evalCavity A k k = 0 := by
            dsimp only [CavityDiagram.evalCavity_eq]
            refine Finset.sum_eq_zero fun φ hφ ↦ ?_
            obtain ⟨_, h0, h1⟩ := Finset.mem_filter.mp hφ
            have h01 := φ.injective (h0.trans h1.symm)
            have hv := congrArg Fin.val h01
            rw [Fin.val_zero, fin_val_one_of_add_two] at hv; omega
          rw [hself1, hself2]
        · rw [hτ, evalCavityRootedTree_mk a ha_tree A hki]
      dsimp only
      rw [hsum_erase, hext, evalCavityRootedTree_mk a.extendRoot _ A hij,
        ← nbStepForward_ofVectorDiagram_eq a,
        (CavityDiagram.ofVectorDiagram a).evalCavity_nbStep hA hij]
      rw [add_sub_cancel_left, List.map_map]
      simp only [Function.comp_def, one_mul, Fin.sum_univ_def]
  have hsum : ∀ (S : Finset RootedTree) (c : RootedTree → ℝ),
      CavityDiagramEqInf
        (fun n A i j ↦ ∑ τ ∈ S, c τ *
          ∑ k ∈ Finset.univ.erase j, A i k * evalCavityRootedTree τ A k i)
        (fun n A i j ↦ ∑ τ ∈ S, c τ *
          evalCavityRootedTree (extendRootEquiv τ).toRootedTree A i j) := by
    intro S c
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact CavityDiagramEqInf.refl _
    | insert τ s hτ ih =>
      simp only [Finset.sum_insert hτ]
      exact ((htree τ).const_mul (c τ)).add ih
  have hmain := hsum (omegaExpand X).support (omegaExpand X)
  have hL : (fun n A i j ↦ ∑ τ ∈ (omegaExpand X).support, omegaExpand X τ *
      ∑ k ∈ Finset.univ.erase j, A i k * evalCavityRootedTree τ A k i) =
      fun n A i j ↦ ∑ k ∈ Finset.univ.erase j, A i k * cavityTreeEval X n A k i := by
    funext n A i j
    simp only [cavityTreeEval_eq, Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
  have hR : (fun n A i j ↦ ∑ τ ∈ (omegaExpand X).support, omegaExpand X τ *
      evalCavityRootedTree (extendRootEquiv τ).toRootedTree A i j) =
      cavityTreeEval (plusOp X) := by
    funext n A i j
    simp only [cavityTreeEval_eq]
    have hexp : omegaExpand (plusOp X) =
        (omegaExpand X).sum fun τ c ↦
          Finsupp.single (extendRootEquiv τ).toRootedTree c := by
      ext ρ
      rw [omegaExpand_apply]
      conv_lhs => rw [← sum_omegaExpand_smul_ZInf X]
      rw [Finsupp.sum, map_sum, omegaCoeff_sum, Finsupp.sum_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [map_smul, plusOp_ZInf, omegaCoeff_smul, ← ZInf_oneBranch (extendRootEquiv τ),
        omegaCoeff_ZInf]
      by_cases h : (extendRootEquiv τ).toRootedTree = ρ
      · subst h; simp
      · simp [h]
    rw [hexp, Finsupp.sum_sum_index (by intro; simp) (by intro _ _ _; ring), Finsupp.sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp)]
  rwa [hL, hR] at hmain

private theorem cavityDiagramEqInf_mvPolynomial_strong {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    {x y : Fin m → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : ∀ r, IsStrongOrderOneCavityExpr (x r))
    (hy : ∀ r, IsStrongOrderOneCavityExpr (y r))
    (hxy : ∀ r, CavityDiagramEqInf (x r) (y r)) :
    CavityDiagramEqInf
      (fun n A i j ↦ MvPolynomial.aeval (fun r ↦ x r n A i j) p)
      (fun n A i j ↦ MvPolynomial.aeval (fun r ↦ y r n A i j) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply]
    exact CavityDiagramEqInf.refl _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p r hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    have hpx : IsStrongOrderOneCavityExpr
        (fun n A i j ↦ MvPolynomial.aeval (fun s ↦ x s n A i j) p) :=
      IsStrongOrderOneCavityExpr.mvPolynomial p hx
    have hpy : IsStrongOrderOneCavityExpr
        (fun n A i j ↦ MvPolynomial.aeval (fun s ↦ y s n A i j) p) :=
      IsStrongOrderOneCavityExpr.mvPolynomial p hy
    have h1 := hp.mul_right_strong (hx r)
    have h2 := (hxy r).mul_right_strong hpy
    have h2' : CavityDiagramEqInf
        (fun n A i j ↦ MvPolynomial.aeval (fun s ↦ y s n A i j) p * x r n A i j)
        (fun n A i j ↦ MvPolynomial.aeval (fun s ↦ y s n A i j) p * y r n A i j) := by
      have hL : (fun n A i j ↦ x r n A i j * MvPolynomial.aeval (fun s ↦ y s n A i j) p) =
          fun n A i j ↦ MvPolynomial.aeval (fun s ↦ y s n A i j) p * x r n A i j := by
        funext n A i j; ring
      have hR : (fun n A i j ↦ y r n A i j * MvPolynomial.aeval (fun s ↦ y s n A i j) p) =
          fun n A i j ↦ MvPolynomial.aeval (fun s ↦ y s n A i j) p * y r n A i j := by
        funext n A i j; ring
      rwa [hL, hR] at h2
    exact h1.trans h2'

/-- **Lemma `lem:mij-structure`** (`results-statement.tex`): for every $t \ge 0$, the belief
propagation message $m^t_{i \to j}$ is asymptotically equivalent (in `CavityDiagramEqInf`) to
the linear combination `cavityTreeEval (bpMsgState f t)` of rooted trees hanging off $i$ with
no edges between the roots and nothing attached to $j$. -/
theorem bpMsg_tree_structure (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) :
    ∀ t : ℕ, CavityDiagramEqInf (bpMsg f t) (cavityTreeEval (bpMsgState f t)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      have hconst : cavityTreeEval (bpMsgState f 0) = fun _ _ i j ↦
          if i = j then 0 else MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) (f 0) := by
        funext n A i j
        by_cases hij : i = j
        · subst hij; simp [cavityTreeEval_self]
        · rw [ite_eq_right hij]
          cases n with
          | zero => exact Fin.elim0 i
          | succ m =>
            obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
            rw [cavityTreeEval_eq_treeEval_submatrixDel]
            have hst : bpMsgState f 0 =
                MvPolynomial.C (MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) (f 0)) := by
              unfold bpMsgState
              have harg : (fun r : Fin 1 ↦ ampState f r.1) = fun _ ↦ (1 : OmegaSpace) := by
                funext s; rw [Fin.val_eq_zero s, ampState_zero]
              rw [harg]
              induction f 0 using MvPolynomial.induction_on with
              | C c => simp
              | add p q hp hq => simp [hp, hq]
              | mul_X p _ hp => simp [hp]
            rw [hst, show MvPolynomial.C (MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) (f 0)) =
                (MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) (f 0)) •
                  (ZInf RootedTree.singleton) by
                rw [ZInf_singleton, MvPolynomial.smul_eq_C_mul, mul_one]]
            rw [treeEval_smul, treeEval_ZInf]
            have h1 : RootedTree.singleton.1.evalVector (submatrixDel A j) r = 1 :=
              VectorDiagram.evalVector_singleton _ _
            rw [h1, mul_one]
      rw [hconst]
      refine ⟨[], fun _ h ↦ absurd h List.not_mem_nil, fun n _ A _ i j hij ↦ ?_⟩
      simp [bpMsg_zero, hij]
    | succ t =>
      let argBP (s : Fin (t + 2)) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
        if s.1 = 0 then 1 else ∑ k ∈ Finset.univ.erase j, A i k * bpMsg f (s.1 - 1) n A k i
      let argTr (s : Fin (t + 2)) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
        cavityTreeEval (ampState f s.1) n A i j
      have harg_bp : ∀ s, IsStrongOrderOneCavityExpr (argBP s) := fun s ↦ by
        dsimp only [argBP]
        by_cases hs0 : s.1 = 0
        · simp only [hs0, ↓reduceIte]; exact IsStrongOrderOneCavityExpr.const 1
        · simp only [hs0, ↓reduceIte]
          exact (bpMsg_isStrongOrderOne f (s.1 - 1)).nbStep (bpMsg_self f (s.1 - 1))
      have harg_tr : ∀ s, IsStrongOrderOneCavityExpr (argTr s) := fun s ↦
        cavityTreeEval_isStrongOrderOne (ampState f s.1)
      have harg_eq : ∀ s, CavityDiagramEqInf (argBP s) (argTr s) := fun s ↦ by
        dsimp only [argBP, argTr]
        by_cases hs0 : s.1 = 0
        · simp only [hs0, ↓reduceIte]
          refine ⟨[], fun _ h ↦ absurd h List.not_mem_nil, fun n _ A _ i j hij ↦ ?_⟩
          simp only [List.map_nil, List.sum_nil]
          cases n with
          | zero => exact Fin.elim0 i
          | succ m =>
            obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
            rw [cavityTreeEval_eq_treeEval_submatrixDel]
            rw [ampState_zero, ← ZInf_singleton, treeEval_ZInf]
            have h1 : RootedTree.singleton.1.evalVector (submatrixDel A j) r = 1 :=
              VectorDiagram.evalVector_singleton _ _
            rw [h1, sub_self]
        · simp only [hs0, ↓reduceIte]
          have h1 := (ih (s.1 - 1) (by omega)).nbStep (bpMsg_self f (s.1 - 1))
            (cavityTreeEval_self (bpMsgState f (s.1 - 1)))
          have h2 := cavityTreeEval_nbStep (bpMsgState f (s.1 - 1))
          have hs_eq : s.1 = (s.1 - 1) + 1 := by omega
          have hst : plusOp (bpMsgState f (s.1 - 1)) = ampState f s.1 := by
            conv_rhs => rw [hs_eq, ampState_succ]
          rw [hst] at h2
          exact h1.trans h2
      have hpoly := cavityDiagramEqInf_mvPolynomial_strong (f (t + 1)) harg_bp harg_tr harg_eq
      have hct := cavityTreeEval_mvPolynomial (fun s : Fin (t + 2) ↦ ampState f s.1) (f (t + 1))
      have htr := hpoly.trans hct
      obtain ⟨L, hL, heq⟩ := htr
      refine ⟨L, hL, fun n hn A hA i j hij ↦ ?_⟩
      have h := heq n hn A hA i j hij
      have hbp : bpMsg f (t + 1) n A i j =
          MvPolynomial.aeval (fun s ↦ argBP s n A i j) (f (t + 1)) := by
        rw [bpMsg_succ, ite_eq_right hij]
      rw [hbp]
      exact h

end Papers.arxiv_2404_07881
