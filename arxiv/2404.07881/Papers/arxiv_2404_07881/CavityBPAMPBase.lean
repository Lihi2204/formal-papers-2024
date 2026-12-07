module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.CavityStrongOrder

/-!
# Belief Propagation with Memory, AMP, and `thm:bp-amp`

This module defines Belief Propagation with memory (`bpMsg`, `bpW`, `bpOutput`) and Approximate
Message Passing (`onsagerCoeff`, `ampW`, `ampOutput`), proves the two approximation lemmas
`lem_approx1` (`eq:approx1`) and `lem_approx2` (`eq:approx2`), and deduces `bpW_eqInf_ampW`,
`bp_amp_equivalence` (`thm:bp-amp`), and `bp_amp_equivalence_approxOTildeHalf`.
-/

namespace Papers.arxiv_2404_07881

public section

/-! ### Section 3: BP with Memory, AMP, `eq:approx1`, `eq:approx2`, and `thm:bp-amp` -/

/-- Cavity messages $m^{t}_{i \to j}$ of Belief Propagation with memory (`eq:bp-memory`),
with diagonal entries $m^{t}_{i \to i} = 0$ and $m^{0}_{i \to j} = f_0(1)$ (which equals $1$ when
$f_0(x) = x$). Variable `0 : Fin (t + 1)` corresponds to $w^0 = 1$, and variable `s` with
$1 \le s \le t$ corresponds to $\sum_{k \ne j} A_{ik} m^{s-1}_{k \to i}$. -/
@[expose] noncomputable def bpMsg (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) :
    ℕ → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ
  | 0 => fun _ _ i j ↦
      if i = j then 0 else MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) (f 0)
  | t + 1 => fun n A i j ↦
      if i = j then 0
      else MvPolynomial.aeval
        (fun s : Fin (t + 2) ↦
          if s.1 = 0 then (1 : ℝ)
          else ∑ k ∈ Finset.univ.erase j, A i k * bpMsg f (s.1 - 1) n A k i)
        (f (t + 1))

theorem bpMsg_zero (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    bpMsg f 0 n A i j =
      if i = j then 0 else MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) (f 0) := by
  rw [bpMsg]

theorem bpMsg_succ (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    bpMsg f (t + 1) n A i j =
      if i = j then 0
      else MvPolynomial.aeval
        (fun s : Fin (t + 2) ↦
          if s.1 = 0 then (1 : ℝ)
          else ∑ k ∈ Finset.univ.erase j, A i k * bpMsg f (s.1 - 1) n A k i)
        (f (t + 1)) := by
  rw [bpMsg]

theorem bpMsg_self (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    bpMsg f t n A i i = 0 := by
  cases t <;> simp [bpMsg]

/-- Auxiliary BP vector iterates $w^0 = \vec{1}$ and $w^{t+1}_i = \sum_{k=1}^n A_{ik} m^t_{k \to i}$
(`sec:bp-amp-heuristic`). -/
@[expose] noncomputable def bpW (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) :
    ℕ → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ
  | 0 => fun _ _ _ ↦ 1
  | t + 1 => fun n A i ↦ ∑ k : Fin n, A i k * bpMsg f t n A k i

/-- Output $m^{t, \mathrm{BP}}_i = \widetilde{f}_t(w^0_i, w^1_i, \dots, w^t_i)$ of BP with memory
(`eq:bp-memory`). -/
@[expose] noncomputable def bpOutput (f fTilde : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ)
    (t n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  MvPolynomial.aeval (fun s : Fin (t + 1) ↦ bpW f s.1 n A i) (fTilde t)

/-- Onsager reaction coefficient
$b_{s, t} = \frac{1}{n} \sum_{i=1}^n \frac{\partial f_t}{\partial w^s}(w^0_i, \dots, w^t_i)$
for $1 \le s \le t$ (`eq:amp`). -/
@[expose] noncomputable def onsagerCoeff (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ)
    (t : ℕ) (s : Fin t) (w : Fin (t + 1) → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    MvPolynomial.aeval (fun r : Fin (t + 1) ↦ w r n A i) (MvPolynomial.pderiv s.succ (f t))

/-- Approximate Message Passing (AMP) iterates $w^{0} = \vec{1}$,
$w^{t+1} = A f_t(w^0, \dots, w^t) - \sum_{s=1}^t b_{s, t} f_{s-1}(w^0, \dots, w^{s-1})$
(`eq:amp`). -/
@[expose] noncomputable def ampW (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) :
    ℕ → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ
  | 0 => fun _ _ _ ↦ 1
  | t + 1 => fun n A i ↦
      (∑ k : Fin n, A i k * MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampW f r.1 n A k) (f t)) -
      ∑ s : Fin t,
        onsagerCoeff f t s (fun r ↦ ampW f r.1) n A *
          MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1)

theorem ampW_zero (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ampW f 0 n A i = 1 := by
  rw [ampW]

theorem ampW_succ (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ampW f (t + 1) n A i =
      (∑ k : Fin n, A i k * MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampW f r.1 n A k) (f t)) -
      ∑ s : Fin t,
        onsagerCoeff f t s (fun r ↦ ampW f r.1) n A *
          MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1) := by
  rw [ampW]

/-- Output $m^{t, \mathrm{AMP}}_i = \widetilde{f}_t(w^0_i, \dots, w^t_i)$ of AMP
(`eq:amp-output`). -/
@[expose] noncomputable def ampOutput (f fTilde : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ)
    (t n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  MvPolynomial.aeval (fun s : Fin (t + 1) ↦ ampW f s.1 n A i) (fTilde t)

private theorem aeval_eq_eval {ι : Type*} (v : ι → ℝ) (p : MvPolynomial ι ℝ) :
    MvPolynomial.aeval v p = MvPolynomial.eval v p := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ _ _ => simp
  | mul_X _ _ _ => simp

private theorem isOrderAtMostOneVectorExpr_aeval {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    {x : Fin m → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hx : ∀ r, IsOrderAtMostOneVectorExpr (x r)) :
    IsOrderAtMostOneVectorExpr (fun n A i ↦ MvPolynomial.aeval (fun r ↦ x r n A i) p) := by
  have h := (vectorDiagramEqInf_mvPolynomial p hx hx (fun r ↦ VectorDiagramEqInf.refl (x r))).1
  have heq : (fun n A i ↦ MvPolynomial.eval (fun r ↦ x r n A i) p) =
      fun n A i ↦ MvPolynomial.aeval (fun r ↦ x r n A i) p := by
    funext n A i; exact (aeval_eq_eval _ p).symm
  rwa [heq] at h

private theorem vectorDiagramEqInf_aeval {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    {x y : Fin m → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hx : ∀ r, IsOrderAtMostOneVectorExpr (x r))
    (hy : ∀ r, IsOrderAtMostOneVectorExpr (y r))
    (hxy : ∀ r, VectorDiagramEqInf (x r) (y r)) :
    VectorDiagramEqInf
      (fun n A i ↦ MvPolynomial.aeval (fun r ↦ x r n A i) p)
      (fun n A i ↦ MvPolynomial.aeval (fun r ↦ y r n A i) p) := by
  have h := (vectorDiagramEqInf_mvPolynomial p hx hy hxy).2.2
  have hx' : (fun n A i ↦ MvPolynomial.eval (fun r ↦ x r n A i) p) =
      fun n A i ↦ MvPolynomial.aeval (fun r ↦ x r n A i) p := by
    funext n A i; exact (aeval_eq_eval _ p).symm
  have hy' : (fun n A i ↦ MvPolynomial.eval (fun r ↦ y r n A i) p) =
      fun n A i ↦ MvPolynomial.aeval (fun r ↦ y r n A i) p := by
    funext n A i; exact (aeval_eq_eval _ p).symm
  rwa [hx', hy'] at h

theorem bpMsg_isStrongOrderOne (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) :
    ∀ t : ℕ, IsStrongOrderOneCavityExpr (bpMsg f t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      refine (IsStrongOrderOneCavityExpr.const
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) (f 0))).of_eq_on_ne ?_
      intro n _ A _ i j hij
      simp [bpMsg, hij]
    | succ t =>
      have harg : ∀ s : Fin (t + 2), IsStrongOrderOneCavityExpr
          (fun n A i j ↦ if s.1 = 0 then (1 : ℝ)
            else ∑ k ∈ Finset.univ.erase j, A i k * bpMsg f (s.1 - 1) n A k i) := by
        intro s
        by_cases hs0 : s.1 = 0
        · simp only [hs0, ↓reduceIte]; exact IsStrongOrderOneCavityExpr.const 1
        · simp only [hs0, ↓reduceIte]
          exact (ih (s.1 - 1) (by omega)).nbStep (bpMsg_self f (s.1 - 1))
      refine (IsStrongOrderOneCavityExpr.mvPolynomial (f (t + 1)) harg).of_eq_on_ne ?_
      intro n _ A _ i j hij
      simp [bpMsg, hij]

theorem bpW_isOrderAtMostOne (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) :
    IsOrderAtMostOneVectorExpr (bpW f t) := by
  cases t with
  | zero => exact IsOrderAtMostOneVectorExpr.const 1
  | succ t => exact (bpMsg_isStrongOrderOne f t).toVectorExpr (bpMsg_self f t)

/-- **Lemma `eq:approx1`** (`results-statement.tex`): first-order cavity Taylor expansion of
$m^{t}_{i \to j}$ around $(w^0_i, \dots, w^t_i)$. -/
theorem lem_approx1 (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) :
    CavityDiagramEqInf (bpMsg f t)
      (fun n A i j ↦
        MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A i) (f t) -
        A i j * ∑ s : Fin t,
          bpMsg f s.1 n A j i *
            MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A i)
              (MvPolynomial.pderiv s.succ (f t))) := by
  cases t with
  | zero =>
    refine ⟨[], fun _ h ↦ absurd h List.not_mem_nil, fun n _ A _ i j hij ↦ ?_⟩
    simp [bpMsg, bpW, hij]
  | succ t =>
    obtain ⟨R, hR⟩ := mvPolynomial_taylor_scaled (f (t + 1))
    let u (r : Fin (t + 2)) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
      bpW f r.1 n A i
    let d (r : Fin (t + 2)) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
      if r.1 = 0 then 0 else bpMsg f (r.1 - 1) n A j i
    have hu : ∀ r, IsOrderAtMostOneCavityExpr (u r) := fun r ↦
      (IsStrongOrderOneCavityExpr.ofVectorExpr (bpW_isOrderAtMostOne f r.1)).to_orderAtMostOne
    have hd : ∀ r, IsOrderAtMostOneCavityExpr (d r) := fun r ↦ by
      dsimp only [d]
      by_cases hr0 : r.1 = 0
      · simp only [hr0, ↓reduceIte]; exact isOrderAtMostOneCavityExpr_const 0
      · simp only [hr0, ↓reduceIte]
        exact (bpMsg_isStrongOrderOne f (r.1 - 1)).swapRoots.to_orderAtMostOne
    let rem (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
      (R.map fun p ↦ A i j ^ p.1 *
        MvPolynomial.aeval (Sum.elim (fun r ↦ u r n A i j) (fun r ↦ d r n A i j)) p.2).sum
    have hrem : IsOrderAtMostOneCavityExpr rem := by
      have hlist : ∀ x ∈ (R.map fun p ↦ fun n A i j ↦ A i j ^ p.1 *
            MvPolynomial.aeval (Sum.elim (fun r ↦ u r n A i j) (fun r ↦ d r n A i j)) p.2),
          IsOrderAtMostOneCavityExpr x := by
        intro x hx
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
        refine isOrderAtMostOneCavityExpr_mul_Aij_pow p.1 ?_
        have hsum_arg : ∀ z : Fin (t + 2) ⊕ Fin (t + 2),
            IsOrderAtMostOneCavityExpr (Sum.elim u d z) := fun z ↦ by
          cases z with
          | inl r => exact hu r
          | inr r => exact hd r
        have hpoly := isOrderAtMostOneCavityExpr_mvPolynomial p.2 hsum_arg
        have heq_fn : (fun n A i j ↦ MvPolynomial.aeval (fun z ↦ Sum.elim u d z n A i j) p.2) =
            fun n A i j ↦ MvPolynomial.aeval
              (Sum.elim (fun r ↦ u r n A i j) (fun r ↦ d r n A i j)) p.2 := by
          funext n A i j
          exact congrArg (fun g ↦ MvPolynomial.aeval g p.2) (funext fun z ↦ by cases z <;> rfl)
        rwa [heq_fn] at hpoly
      have hsum := isOrderAtMostOneCavityExpr_list_sum hlist
      have heq_rem : (fun n A i j ↦ ((R.map fun p ↦ fun n A i j ↦ A i j ^ p.1 *
          MvPolynomial.aeval (Sum.elim (fun r ↦ u r n A i j) (fun r ↦ d r n A i j)) p.2).map
            fun x ↦ x n A i j).sum) = rem := by
        funext n A i j; simp only [rem, List.map_map]; rfl
      rwa [heq_rem] at hsum
    obtain ⟨L, hL, hLeq⟩ := mul_Aij_sq_eqInf_zero hrem
    refine ⟨L, hL, fun n hn A hA i j hij ↦ ?_⟩
    have harg : (fun r : Fin (t + 2) ↦
        if r.1 = 0 then (1 : ℝ)
        else ∑ k ∈ Finset.univ.erase j, A i k * bpMsg f (r.1 - 1) n A k i) =
        fun r : Fin (t + 2) ↦ u r n A i j - A i j * d r n A i j := by
      funext r
      by_cases hr0 : r.1 = 0
      · simp only [u, d, hr0, ↓reduceIte, mul_zero, sub_zero]
        rfl
      · simp only [u, d, hr0, ↓reduceIte]
        have hr_eq : r.1 = (r.1 - 1) + 1 := by omega
        have hbpW : bpW f r.1 n A i =
            ∑ k : Fin n, A i k * bpMsg f (r.1 - 1) n A k i := by
          rw [hr_eq]; rfl
        rw [hbpW, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        ring
    have hsum_d : ∑ r : Fin (t + 2), d r n A i j *
          MvPolynomial.aeval (fun r' ↦ u r' n A i j) (MvPolynomial.pderiv r (f (t + 1))) =
        ∑ s : Fin (t + 1), bpMsg f s.1 n A j i *
          MvPolynomial.aeval (fun r' ↦ bpW f r'.1 n A i)
            (MvPolynomial.pderiv s.succ (f (t + 1))) := by
      rw [Fin.sum_univ_succ]
      simp [u, d]
    have hbp : bpMsg f (t + 1) n A i j =
        MvPolynomial.aeval (fun r ↦ u r n A i j - A i j * d r n A i j) (f (t + 1)) := by
      rw [bpMsg]; dsimp only; rw [ite_eq_right hij, harg]
    have htay := hR (A i j) (fun r ↦ u r n A i j) (fun r ↦ d r n A i j)
    dsimp only
    rw [hbp, htay, hsum_d]
    have hrem_eq := hLeq n hn A hA i j hij
    simp only [sub_zero] at hrem_eq
    have hdiff : MvPolynomial.aeval (fun r ↦ u r n A i j) (f (t + 1)) -
        A i j * ∑ s : Fin (t + 1), bpMsg f s.1 n A j i *
          MvPolynomial.aeval (fun r' ↦ bpW f r'.1 n A i)
            (MvPolynomial.pderiv s.succ (f (t + 1))) +
        A i j * (A i j * rem n A i j) -
        (MvPolynomial.aeval (fun r : Fin (t + 2) ↦ bpW f r.1 n A i) (f (t + 1)) -
          A i j * ∑ s : Fin (t + 1), bpMsg f s.1 n A j i *
            MvPolynomial.aeval (fun r' : Fin (t + 2) ↦ bpW f r'.1 n A i)
              (MvPolynomial.pderiv s.succ (f (t + 1)))) =
        A i j * (A i j * rem n A i j) := by
      dsimp only [u]; ring
    rw [hdiff]
    exact hrem_eq

/-- **Lemma `eq:approx2`** (`results-statement.tex`): replacing $A_{ik}^2 m^{s-1}_{i \to k}$
by $\frac{1}{n} f_{s-1}(w^0_i, \dots, w^{s-1}_i)$ inside the Onsager sum. -/
theorem lem_approx2 (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) (s : Fin t) :
    VectorDiagramEqInf
      (fun n A i ↦ ∑ k : Fin n, A i k ^ 2 * bpMsg f s.1 n A i k *
        MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k)
          (MvPolynomial.pderiv s.succ (f t)))
      (fun n A i ↦
        onsagerCoeff f t s (fun r ↦ bpW f r.1) n A *
          MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1)) := by
  let g (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : ℝ :=
    MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (MvPolynomial.pderiv s.succ (f t))
  let h_i (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
    MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1)
  have hg : IsOrderAtMostOneVectorExpr g :=
    isOrderAtMostOneVectorExpr_aeval (MvPolynomial.pderiv s.succ (f t))
      (fun r ↦ bpW_isOrderAtMostOne f r.1)
  have hh : IsOrderAtMostOneVectorExpr h_i :=
    isOrderAtMostOneVectorExpr_aeval (f s.1) (fun r ↦ bpW_isOrderAtMostOne f r.1)
  -- Step 1 (`eq:first-step-cavity`): replace m^{s-1}_{i → k} by h_i(i)
  have hstep1 : VectorDiagramEqInf
      (fun n A i ↦ ∑ k : Fin n, A i k ^ 2 * bpMsg f s.1 n A i k * g n A k)
      (fun n A i ↦ h_i n A i * ∑ k : Fin n, A i k ^ 2 * g n A k) := by
    -- Cavity difference: A_{ik} * (m^{s-1}_{i → k} - h_i(i)) * g(k) is A_{ik}^2 * (order ≤ 1)
    let diffCav (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (k i : Fin n) : ℝ :=
      if k = i then 0 else A i k * (bpMsg f s.1 n A i k - h_i n A i) * g n A k
    have hdiff_cav : CavityDiagramEqInf diffCav (fun _ _ _ _ ↦ 0) := by
      cases hs : s.1 with
      | zero =>
        refine ⟨[], fun _ h ↦ absurd h List.not_mem_nil, fun n _ A _ k i hki ↦ ?_⟩
        dsimp only [diffCav, h_i]
        rw [ite_eq_right hki, sub_zero]
        have hbp0 : bpMsg f s.1 n A i k =
            MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) (f 0) := by
          rw [hs, bpMsg]; exact ite_eq_right hki.symm
        have hhi0 : MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1) =
            MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) (f 0) := by
          have : ∀ (m : ℕ) (hm : m = 0),
              MvPolynomial.aeval (fun r : Fin (m + 1) ↦ bpW f r.1 n A i) (f m) =
                MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) (f 0) := by
            intro m hm; subst hm
            exact congrArg (fun v ↦ MvPolynomial.aeval v (f 0))
              (funext fun r ↦ by rw [Fin.val_eq_zero r]; rfl)
          exact this s.1 hs
        rw [hbp0, hhi0]; simp
      | succ s' =>
        obtain ⟨S, hS⟩ := mvPolynomial_taylor_zero_order (f (s' + 1))
        let u (r : Fin (s' + 2)) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (k i : Fin n) : ℝ :=
          bpW f r.1 n A i
        let d (r : Fin (s' + 2)) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (k i : Fin n) : ℝ :=
          if r.1 = 0 then 0 else bpMsg f (r.1 - 1) n A k i
        have hu : ∀ r, IsOrderAtMostOneCavityExpr (u r) := fun r ↦
          (IsStrongOrderOneCavityExpr.ofVectorExpr
            (bpW_isOrderAtMostOne f r.1)).swapRoots.to_orderAtMostOne
        have hd : ∀ r, IsOrderAtMostOneCavityExpr (d r) := fun r ↦ by
          dsimp only [d]
          by_cases hr0 : r.1 = 0
          · simp only [hr0, ↓reduceIte]; exact isOrderAtMostOneCavityExpr_const 0
          · simp only [hr0, ↓reduceIte]
            exact (bpMsg_isStrongOrderOne f (r.1 - 1)).to_orderAtMostOne
        let rem (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (k i : Fin n) : ℝ :=
          (S.map fun p ↦ A k i ^ p.1 *
            MvPolynomial.aeval (Sum.elim (fun r ↦ u r n A k i) (fun r ↦ d r n A k i)) p.2).sum *
          g n A k
        have hrem : IsOrderAtMostOneCavityExpr rem := by
          have hS_ord : IsOrderAtMostOneCavityExpr (fun n A k i ↦
              (S.map fun p ↦ A k i ^ p.1 *
                MvPolynomial.aeval
                  (Sum.elim (fun r ↦ u r n A k i) (fun r ↦ d r n A k i)) p.2).sum) := by
            have hlist : ∀ x ∈ (S.map fun p ↦ fun n A k i ↦ A k i ^ p.1 *
                  MvPolynomial.aeval
                    (Sum.elim (fun r ↦ u r n A k i) (fun r ↦ d r n A k i)) p.2),
                IsOrderAtMostOneCavityExpr x := by
              intro x hx
              obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
              refine isOrderAtMostOneCavityExpr_mul_Aij_pow p.1 ?_
              have hsum_arg : ∀ z : Fin (s' + 2) ⊕ Fin (s' + 2),
                  IsOrderAtMostOneCavityExpr (Sum.elim u d z) := fun z ↦ by
                cases z with
                | inl r => exact hu r
                | inr r => exact hd r
              have hpoly := isOrderAtMostOneCavityExpr_mvPolynomial p.2 hsum_arg
              have heq_fn :
                  (fun n A k i ↦ MvPolynomial.aeval (fun z ↦ Sum.elim u d z n A k i) p.2) =
                  fun n A k i ↦ MvPolynomial.aeval
                    (Sum.elim (fun r ↦ u r n A k i) (fun r ↦ d r n A k i)) p.2 := by
                funext n A k i
                exact congrArg (fun g ↦ MvPolynomial.aeval g p.2)
                  (funext fun z ↦ by cases z <;> rfl)
              rwa [heq_fn] at hpoly
            have hsum := isOrderAtMostOneCavityExpr_list_sum hlist
            have heq_S : (fun n A k i ↦ ((S.map fun p ↦ fun n A k i ↦ A k i ^ p.1 *
                MvPolynomial.aeval
                  (Sum.elim (fun r ↦ u r n A k i) (fun r ↦ d r n A k i)) p.2).map
                  fun x ↦ x n A k i).sum) =
                fun n A k i ↦ (S.map fun p ↦ A k i ^ p.1 *
                  MvPolynomial.aeval
                    (Sum.elim (fun r ↦ u r n A k i) (fun r ↦ d r n A k i)) p.2).sum := by
              funext n A k i; simp only [List.map_map]; rfl
            rwa [heq_S] at hsum
          exact isOrderAtMostOneCavityExpr_mul hS_ord
            (IsStrongOrderOneCavityExpr.ofVectorExpr hg).to_orderAtMostOne
        obtain ⟨L, hL, hLeq⟩ := mul_Aij_sq_eqInf_zero hrem
        refine ⟨L, hL, fun n hn A hA k i hki ↦ ?_⟩
        have harg : (fun r : Fin (s' + 2) ↦
            if r.1 = 0 then (1 : ℝ)
            else ∑ l ∈ Finset.univ.erase k, A i l * bpMsg f (r.1 - 1) n A l i) =
            fun r : Fin (s' + 2) ↦ u r n A k i - A k i * d r n A k i := by
          funext r
          by_cases hr0 : r.1 = 0
          · simp only [u, d, hr0, ↓reduceIte, mul_zero, sub_zero]
            rfl
          · simp only [u, d, hr0, ↓reduceIte]
            have hr_eq : r.1 = (r.1 - 1) + 1 := by omega
            have hbpW : bpW f r.1 n A i =
                ∑ l : Fin n, A i l * bpMsg f (r.1 - 1) n A l i := by
              rw [hr_eq]; rfl
            rw [hbpW, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hA k i]
            ring
        have hbp : bpMsg f (s' + 1) n A i k =
            MvPolynomial.aeval (fun r ↦ u r n A k i - A k i * d r n A k i) (f (s' + 1)) := by
          rw [bpMsg]; dsimp only; rw [ite_eq_right hki.symm, harg]
        have hhi : h_i n A i = MvPolynomial.aeval (fun r ↦ u r n A k i) (f (s' + 1)) := by
          dsimp only [h_i, u]; rw [hs]
        have htay := hS (A k i) (fun r ↦ u r n A k i) (fun r ↦ d r n A k i)
        have hval : diffCav n A k i = A k i * (A k i * rem n A k i) := by
          simp only [diffCav, hki, ↓reduceIte, hs, hbp, hhi, htay, rem, hA i k]
          ring
        dsimp only
        rw [sub_zero, hval]
        simpa [sub_zero] using hLeq n hn A hA k i hki
    have hvec_diff :=
      hdiff_cav.toVectorDiagramEqInf (fun _ _ _ ↦ by simp [diffCav]) (fun _ _ _ ↦ rfl)
    -- Diagonal term k = i is A_{ii}^2 * h_i(i) * g(i) = A_{ii} * (A_{ii} * h_i(i) * g(i)) ≃_∞ 0
    have hdiag_hg : IsOrderAtMostOneVectorExpr (fun n A i ↦ h_i n A i * g n A i) := hh.mul hg
    have hdiag1 :
        VectorDiagramEqInf (fun n A i ↦ A i i * (h_i n A i * g n A i)) (fun _ _ _ ↦ 0) :=
      mul_Aii_eqInf_zero hdiag_hg
    have hdiag1_ord : IsOrderAtMostOneVectorExpr (fun n A i ↦ A i i * (h_i n A i * g n A i)) := by
      obtain ⟨L, hL, heq⟩ := hdiag1
      exact ⟨L, fun t ht ↦ (hL t ht).to_orderAtMostOne,
        fun n hn A hA i ↦ by simpa using heq n hn A hA i⟩
    have hdiag2 :
        VectorDiagramEqInf (fun n A i ↦ A i i * (A i i * (h_i n A i * g n A i))) (fun _ _ _ ↦ 0) :=
      mul_Aii_eqInf_zero hdiag1_ord
    have hcomb := hvec_diff.add (hdiag2.const_mul (-1))
    have hL_eq : (fun n A i ↦
        (∑ k : Fin n, A i k * diffCav n A k i) +
        (-1 : ℝ) * (A i i * (A i i * (h_i n A i * g n A i)))) =
        fun n A i ↦ (∑ k : Fin n, A i k ^ 2 * bpMsg f s.1 n A i k * g n A k) -
          h_i n A i * ∑ k : Fin n, A i k ^ 2 * g n A k := by
      funext n A i
      conv_lhs =>
        arg 1
        rw [← Finset.add_sum_erase Finset.univ
          (fun k ↦ A i k * diffCav n A k i) (Finset.mem_univ i)]
      conv_rhs =>
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have h0 : diffCav n A i i = 0 := by simp [diffCav]
      rw [h0, mul_zero, zero_add, bpMsg_self]
      have hne : ∑ k ∈ Finset.univ.erase i, A i k * diffCav n A k i =
          ∑ k ∈ Finset.univ.erase i,
            (A i k ^ 2 * bpMsg f s.1 n A i k * g n A k - h_i n A i * (A i k ^ 2 * g n A k)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp only [diffCav, hki, ↓reduceIte]
        ring
      rw [hne]; ring
    have hR_eq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
        (∑ k : Fin n, A i k * (0 : ℝ)) + (-1 : ℝ) * 0) = fun _ _ _ ↦ 0 := by
      funext _ _ _; simp
    rw [hL_eq, hR_eq] at hcomb
    obtain ⟨L, hL, heq⟩ := hcomb
    exact ⟨L, hL, fun n hn A hA i ↦ by simpa [sub_zero] using heq n hn A hA i⟩
  -- Step 2 (`eq:second-step-cavity`): ∑_k A_{ik}^2 g(k) ≃_∞ n^{-1} ∑_k g(k), then × h_i(i)
  have hstep2_raw := sum_A_sq_eqInf_avg hg
  have hstep2 : VectorDiagramEqInf
      (fun n A i ↦ h_i n A i * ∑ k : Fin n, A i k ^ 2 * g n A k)
      (fun n A i ↦ onsagerCoeff f t s (fun r ↦ bpW f r.1) n A * h_i n A i) := by
    have hdiff : VectorDiagramEqInf
        (fun n A i ↦ (∑ k : Fin n, A i k ^ 2 * g n A k) - (n : ℝ)⁻¹ * ∑ k : Fin n, g n A k)
        (fun _ _ _ ↦ 0) := by
      obtain ⟨L, hL, heq⟩ := hstep2_raw
      exact ⟨L, hL, fun n hn A hA i ↦ by dsimp only; rw [sub_zero]; exact heq n hn A hA i⟩
    have hmul := vectorDiagramEqInf_mul_zero_left hdiff hh
    obtain ⟨L, hL, heq⟩ := hmul
    refine ⟨L, hL, fun n hn A hA i ↦ ?_⟩
    have h1 := heq n hn A hA i
    dsimp only at h1 ⊢
    rw [sub_zero] at h1
    rw [← h1]; dsimp only [onsagerCoeff, g]; ring
  exact hstep1.trans hstep2

/-- **BP–AMP vector equivalence**: for every $t \ge 0$, $w^{t, \mathrm{BP}} \simeq_\infty
w^{t, \mathrm{AMP}}$ and $w^{t, \mathrm{AMP}}$ is an order-$\le 1$ vector diagram expression. -/
theorem bpW_eqInf_ampW (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) :
    ∀ t : ℕ, VectorDiagramEqInf (bpW f t) (ampW f t) ∧ IsOrderAtMostOneVectorExpr (ampW f t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      exact ⟨by dsimp only [bpW]; rw [ampW]; exact VectorDiagramEqInf.refl _,
        by rw [ampW]; exact IsOrderAtMostOneVectorExpr.const 1⟩
    | succ t =>
      -- Step 1: bpW (t + 1) ≃_∞ A * f_t(bpW) - ∑ s, b_{s, t}(bpW) * f_s(bpW)
      have hft_bp_ord : IsOrderAtMostOneVectorExpr
          (fun n A i ↦ MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A i) (f t)) :=
        isOrderAtMostOneVectorExpr_aeval (f t) (fun r ↦ bpW_isOrderAtMostOne f r.1)
      have hbp_approx : VectorDiagramEqInf (bpW f (t + 1))
          (fun n A i ↦
            (∑ k : Fin n, A i k *
              MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (f t)) -
            ∑ s : Fin t,
              onsagerCoeff f t s (fun r ↦ bpW f r.1) n A *
                MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1)) := by
        -- From `lem_approx1 f t`, multiply by A i k and sum over k ≠ i
        let rhs1 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (k i : Fin n) : ℝ :=
          if k = i then 0
          else MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (f t) -
            A k i * ∑ s : Fin t, bpMsg f s.1 n A i k *
              MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k)
                (MvPolynomial.pderiv s.succ (f t))
        have h1_cav : CavityDiagramEqInf (bpMsg f t) rhs1 := by
          obtain ⟨L, hL, heq⟩ := lem_approx1 f t
          exact ⟨L, hL, fun n hn A hA k i hki ↦ by
            simp only [rhs1, hki, ↓reduceIte]; exact heq n hn A hA k i hki⟩
        have h1_vec := h1_cav.toVectorDiagramEqInf (bpMsg_self f t) (fun _ _ _ ↦ by simp [rhs1])
        -- Diagonal correction: at k = i, A i i * f_t(bpW i) ≃_∞ 0
        have hdiag_ft := mul_Aii_eqInf_zero hft_bp_ord
        -- Compare ∑_k A_{ik} rhs1_{k,i} with A f_t(bpW) - ∑_s ∑_k A_{ik}^2 m^s_{i→k} ∂_s f_t(bpW_k)
        have h1_clean : VectorDiagramEqInf (bpW f (t + 1))
            (fun n A i ↦
              (∑ k : Fin n, A i k *
                MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (f t)) -
              ∑ s : Fin t, ∑ k : Fin n, A i k ^ 2 * bpMsg f s.1 n A i k *
                MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k)
                  (MvPolynomial.pderiv s.succ (f t))) := by
          have hsub := h1_vec.add hdiag_ft.symm
          have hL_eq : (fun n A i ↦
              (∑ k : Fin n, A i k * bpMsg f t n A k i) + (0 : ℝ)) = bpW f (t + 1) := by
            funext n A i; simp [bpW]
          have hR_eq : ∀ n, 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ u v, A u v = A v u) →
              ∀ i : Fin n,
                (∑ k : Fin n, A i k * rhs1 n A k i) +
                  A i i * MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A i) (f t) =
                (∑ k : Fin n, A i k *
                  MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (f t)) -
                ∑ s : Fin t, ∑ k : Fin n, A i k ^ 2 * bpMsg f s.1 n A i k *
                  MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k)
                    (MvPolynomial.pderiv s.succ (f t)) := by
            intro n _ A hA i
            rw [← Finset.add_sum_erase Finset.univ
                (fun k ↦ A i k * rhs1 n A k i) (Finset.mem_univ i),
              ← Finset.add_sum_erase Finset.univ
                (fun k ↦ A i k * MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (f t))
                (Finset.mem_univ i)]
            have hr0 : rhs1 n A i i = 0 := by simp [rhs1]
            rw [hr0, mul_zero, zero_add]
            have herase : ∑ k ∈ Finset.univ.erase i, A i k * rhs1 n A k i =
                (∑ k ∈ Finset.univ.erase i, A i k *
                  MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (f t)) -
                ∑ k ∈ Finset.univ.erase i, ∑ s : Fin t, A i k ^ 2 * bpMsg f s.1 n A i k *
                  MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k)
                    (MvPolynomial.pderiv s.succ (f t)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hki : k ≠ i := (Finset.mem_erase.mp hk).1
              simp only [rhs1, hki, ↓reduceIte, mul_sub, Finset.mul_sum, hA k i]
              congr 1; refine Finset.sum_congr rfl fun s _ ↦ by ring
            rw [herase, Finset.sum_comm]
            have hdiag0 : ∀ s : Fin t,
                ∑ k : Fin n, A i k ^ 2 * bpMsg f s.1 n A i k *
                  MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k)
                    (MvPolynomial.pderiv s.succ (f t)) =
                ∑ k ∈ Finset.univ.erase i, A i k ^ 2 * bpMsg f s.1 n A i k *
                  MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k)
                    (MvPolynomial.pderiv s.succ (f t)) := fun s ↦ by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), bpMsg_self]
              simp
            simp_rw [hdiag0]
            ring
          obtain ⟨L, hL, heq⟩ := hsub
          refine ⟨L, hL, fun n hn A hA i ↦ ?_⟩
          have h := heq n hn A hA i
          rw [hL_eq] at h
          dsimp only
          rw [← hR_eq n hn A hA i]
          exact h
        -- Apply `lem_approx2` for each s : Fin t
        have hons_sum : VectorDiagramEqInf
            (fun n A i ↦ ∑ s : Fin t, ∑ k : Fin n, A i k ^ 2 * bpMsg f s.1 n A i k *
              MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k)
                (MvPolynomial.pderiv s.succ (f t)))
            (fun n A i ↦ ∑ s : Fin t,
              onsagerCoeff f t s (fun r ↦ bpW f r.1) n A *
                MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1)) := by
          have hfin : ∀ S : Finset (Fin t),
              VectorDiagramEqInf
                (fun n A i ↦ ∑ s ∈ S, ∑ k : Fin n, A i k ^ 2 * bpMsg f s.1 n A i k *
                  MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k)
                    (MvPolynomial.pderiv s.succ (f t)))
                (fun n A i ↦ ∑ s ∈ S,
                  onsagerCoeff f t s (fun r ↦ bpW f r.1) n A *
                    MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1)) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp only [Finset.sum_empty]; exact VectorDiagramEqInf.refl _
            | insert s S' hs ihS =>
              simp only [Finset.sum_insert hs]
              exact (lem_approx2 f t s).add ihS
          exact hfin Finset.univ
        have hstep := (VectorDiagramEqInf.refl
            (fun n A i ↦ ∑ k : Fin n, A i k *
              MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (f t))).add
          (hons_sum.const_mul (-1))
        have hL_sub : (fun n A i ↦
            (∑ k : Fin n, A i k *
              MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (f t)) +
            (-1 : ℝ) * ∑ s : Fin t, ∑ k : Fin n, A i k ^ 2 * bpMsg f s.1 n A i k *
              MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k)
                (MvPolynomial.pderiv s.succ (f t))) =
            fun n A i ↦
              (∑ k : Fin n, A i k *
                MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (f t)) -
              ∑ s : Fin t, ∑ k : Fin n, A i k ^ 2 * bpMsg f s.1 n A i k *
                MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k)
                  (MvPolynomial.pderiv s.succ (f t)) := by
          funext n A i; ring
        have hR_sub : (fun n A i ↦
            (∑ k : Fin n, A i k *
              MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (f t)) +
            (-1 : ℝ) * ∑ s : Fin t,
              onsagerCoeff f t s (fun r ↦ bpW f r.1) n A *
                MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1)) =
            fun n A i ↦
              (∑ k : Fin n, A i k *
                MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (f t)) -
              ∑ s : Fin t,
                onsagerCoeff f t s (fun r ↦ bpW f r.1) n A *
                  MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1) := by
          funext n A i; ring
        rw [hL_sub, hR_sub] at hstep
        exact h1_clean.trans hstep
      -- Step 2: Replace bpW by ampW on the RHS using IH
      have hft_eq : VectorDiagramEqInf
          (fun n A i ↦ MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A i) (f t))
          (fun n A i ↦ MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampW f r.1 n A i) (f t)) :=
        vectorDiagramEqInf_aeval (f t) (fun r ↦ bpW_isOrderAtMostOne f r.1)
          (fun r ↦ (ih r.1 (by omega)).2) (fun r ↦ (ih r.1 (by omega)).1)
      have hAft_eq := vectorDiagramEqInf_matMul hft_eq
      have hons_eq : ∀ s : Fin t,
          VectorDiagramEqInf
            (fun n A i ↦ onsagerCoeff f t s (fun r ↦ bpW f r.1) n A *
              MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1))
            (fun n A i ↦ onsagerCoeff f t s (fun r ↦ ampW f r.1) n A *
              MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1)) := by
        intro s
        have hpd_eq : VectorDiagramEqInf
            (fun n A i ↦ MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A i)
              (MvPolynomial.pderiv s.succ (f t)))
            (fun n A i ↦ MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampW f r.1 n A i)
              (MvPolynomial.pderiv s.succ (f t))) :=
          vectorDiagramEqInf_aeval (MvPolynomial.pderiv s.succ (f t))
            (fun r ↦ bpW_isOrderAtMostOne f r.1) (fun r ↦ (ih r.1 (by omega)).2)
            (fun r ↦ (ih r.1 (by omega)).1)
        have hb_eq : ScalarDiagramEqInf
            (onsagerCoeff f t s (fun r ↦ bpW f r.1))
            (onsagerCoeff f t s (fun r ↦ ampW f r.1)) :=
          vectorDiagramEqInf_avg hpd_eq
        have hfs_eq : VectorDiagramEqInf
            (fun n A i ↦ MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1))
            (fun n A i ↦ MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1)) :=
          vectorDiagramEqInf_aeval (f s.1)
            (fun r ↦ bpW_isOrderAtMostOne f r.1) (fun r ↦ (ih r.1 (by omega)).2)
            (fun r ↦ (ih r.1 (by omega)).1)
        have hfs_bp_ord : IsOrderAtMostOneVectorExpr
            (fun n A i ↦ MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1)) :=
          isOrderAtMostOneVectorExpr_aeval (f s.1) (fun r ↦ bpW_isOrderAtMostOne f r.1)
        have hb_amp_ord : IsOrderAtMostOneScalarExpr (onsagerCoeff f t s (fun r ↦ ampW f r.1)) :=
          isOrderAtMostOneScalarExpr_avg
            (isOrderAtMostOneVectorExpr_aeval (MvPolynomial.pderiv s.succ (f t))
              (fun r ↦ (ih r.1 (by omega)).2))
        have hmul := vectorDiagramEqInf_mul_scalar hfs_eq hb_eq hfs_bp_ord hb_amp_ord
        have hL : (fun n A i ↦
            MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1) *
              onsagerCoeff f t s (fun r ↦ bpW f r.1) n A) =
            fun n A i ↦ onsagerCoeff f t s (fun r ↦ bpW f r.1) n A *
              MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1) := by
          funext n A i; ring
        have hR : (fun n A i ↦
            MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1) *
              onsagerCoeff f t s (fun r ↦ ampW f r.1) n A) =
            fun n A i ↦ onsagerCoeff f t s (fun r ↦ ampW f r.1) n A *
              MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1) := by
          funext n A i; ring
        rwa [hL, hR] at hmul
      have hons_sum_eq : VectorDiagramEqInf
          (fun n A i ↦ ∑ s : Fin t, onsagerCoeff f t s (fun r ↦ bpW f r.1) n A *
            MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1))
          (fun n A i ↦ ∑ s : Fin t, onsagerCoeff f t s (fun r ↦ ampW f r.1) n A *
            MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1)) := by
        have hfin : ∀ S : Finset (Fin t),
            VectorDiagramEqInf
              (fun n A i ↦ ∑ s ∈ S, onsagerCoeff f t s (fun r ↦ bpW f r.1) n A *
                MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1))
              (fun n A i ↦ ∑ s ∈ S, onsagerCoeff f t s (fun r ↦ ampW f r.1) n A *
                MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1)) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact VectorDiagramEqInf.refl _
          | insert s S' hs ihS =>
            simp only [Finset.sum_insert hs]; exact (hons_eq s).add ihS
        exact hfin Finset.univ
      have hbp_amp : VectorDiagramEqInf (bpW f (t + 1)) (ampW f (t + 1)) := by
        have hcomb := hAft_eq.add (hons_sum_eq.const_mul (-1))
        have hL : (fun n A i ↦
            (∑ k : Fin n, A i k *
              MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (f t)) +
            (-1 : ℝ) * ∑ s : Fin t, onsagerCoeff f t s (fun r ↦ bpW f r.1) n A *
              MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1)) =
            fun n A i ↦
              (∑ k : Fin n, A i k *
                MvPolynomial.aeval (fun r : Fin (t + 1) ↦ bpW f r.1 n A k) (f t)) -
              ∑ s : Fin t, onsagerCoeff f t s (fun r ↦ bpW f r.1) n A *
                MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ bpW f r.1 n A i) (f s.1) := by
          funext n A i; ring
        have hR : (fun n A i ↦
            (∑ k : Fin n, A i k *
              MvPolynomial.aeval (fun r : Fin (t + 1) ↦ ampW f r.1 n A k) (f t)) +
            (-1 : ℝ) * ∑ s : Fin t, onsagerCoeff f t s (fun r ↦ ampW f r.1) n A *
              MvPolynomial.aeval (fun r : Fin (s.1 + 1) ↦ ampW f r.1 n A i) (f s.1)) =
            ampW f (t + 1) := by
          funext n A i; simp [ampW]; ring
        rw [hL, hR] at hcomb
        exact hbp_approx.trans hcomb
      have hamp_ord : IsOrderAtMostOneVectorExpr (ampW f (t + 1)) := by
        obtain ⟨L₀, hL₀, heq₀⟩ := bpW_isOrderAtMostOne f (t + 1)
        obtain ⟨L₁, hL₁, heq₁⟩ := hbp_amp.symm
        refine ⟨L₁ ++ L₀, fun u hu ↦ (List.mem_append.mp hu).elim
          (fun h1 ↦ (hL₁ u h1).to_orderAtMostOne) (hL₀ u), fun n hn A hA i ↦ ?_⟩
        rw [List.map_append, List.sum_append, ← heq₁ n hn A hA i, ← heq₀ n hn A hA i]; ring
      exact ⟨hbp_amp, hamp_ord⟩

/-- **Theorem `thm:bp-amp` (Equivalence of BP and AMP, diagrammatic form)**:
$m^{t, \mathrm{BP}} \simeq_\infty m^{t, \mathrm{AMP}}$ for every constant step $t \ge 0$ and
polynomial nonlinearities $f_s, \widetilde{f}_t$. -/
theorem bp_amp_equivalence (f fTilde : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) :
    VectorDiagramEqInf (bpOutput f fTilde t) (ampOutput f fTilde t) :=
  vectorDiagramEqInf_aeval (fTilde t)
    (fun r ↦ bpW_isOrderAtMostOne f r.1)
    (fun r ↦ (bpW_eqInf_ampW f r.1).2)
    (fun r ↦ (bpW_eqInf_ampW f r.1).1)

/-- **Theorem `thm:bp-amp` (Equivalence of BP and AMP, high-probability $\ell_\infty$ form)**:
with high probability over a Wigner matrix sequence $A$,
$\|m^{t, \mathrm{BP}} - m^{t, \mathrm{AMP}}\|_\infty = \widetilde{O}(n^{-1/2})$. -/
theorem bp_amp_equivalence_approxOTildeHalf
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {μ μ₀ : MeasureTheory.Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    (f fTilde : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) :
    ApproxOTildeHalf P
      (fun n ω ↦ bpOutput f fTilde t n (A n ω))
      (fun n ω ↦ ampOutput f fTilde t n (A n ω)) :=
  vectorDiagramEqInf_approxOTildeHalf hA (bp_amp_equivalence f fTilde t)

end

end Papers.arxiv_2404_07881
