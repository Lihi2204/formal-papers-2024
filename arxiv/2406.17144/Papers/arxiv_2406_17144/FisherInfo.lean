module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "An
   information-geometric approach for network decomposition using the q-state Potts model",
   arXiv:2406.17144 (v1), https://arxiv.org/abs/2406.17144. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17144.PottsModel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# First- and Second-Order Fisher Information in the q-State Potts Model

Formalizes Sections 4 and 5.1 of Alexandre L. M. Levada, *An information-geometric approach for
network decomposition using the q-state Potts model* (`arXiv:2406.17144v1`).

## Main declarations

- `discreteFirstFisherInfo` and `discreteSecondFisherInfo`: first-order $\mathbb{I}(\theta)$
  (Def. 1) and second-order $\mathbb{II}(\theta)$ (Def. 2) Fisher information of a discrete
  parameterized probability mass function, with `discreteFirstFisherInfo_eq_second` proving the
  classical information equality $\mathbb{I}(\theta) = \mathbb{II}(\theta)$.
- `localFirstFisher` and `localSecondFisher`: node-level observed Fisher information quantities
  $\Phi_i(\beta)$ (Eq. 9) and $\Psi_i(\beta)$ (Eq. 10), together with network sample averages
  `avgFirstFisher` $\Phi(\beta)$ (Eq. 7) and `avgSecondFisher` $\Psi(\beta)$ (Eq. 8).
- `localFirstFisher_eq_single_sum` and `localFirstFisher_eq_double_sum`: closed-form expansions
  of $\Phi_i(\beta)$ (Eqs. 11–13).
- `localSecondFisher_eq_double_sum` and `localSecondFisher_eq_half_sq_sum`: closed-form and
  symmetrized variance expansions of $\Psi_i(\beta)$ (Eqs. 15–16).
- `localFirstFisher_eq_localSecondFisher_of_uniform`: sufficiency of uniform local neighbor label
  counts $U_i(\ell) = U_i(x_i)$ for local information equality $\Phi_i(\beta) = \Psi_i(\beta)$
  (Eq. 21).

## Source correspondence

- `paper.tex:114-129` (Defs. 1–2): `discreteFirstFisherInfo`, `discreteSecondFisherInfo`,
  `discreteFirstFisherInfo_eq_second`.
- `paper.tex:141-170` (Eqs. 7–13): `avgFirstFisher`, `avgSecondFisher`, `localFirstFisher`,
  `localSecondFisher`, `localFirstFisher_eq_single_sum`, `localFirstFisher_eq_double_sum`.
- `paper.tex:176-185` (Eqs. 14–16): `localSecondFisher_eq_double_sum`,
  `localSecondFisher_eq_half_sq_sum`.
- `paper.tex:187-222` (Eqs. 17–21): `localFirstFisher_eq_localSecondFisher_of_uniform`.
-/

public section

namespace Papers.arxiv_2406_17144

open Finset Real

section GeneralDiscreteFisher

variable {Ω : Type*} [Fintype Ω]

/-- First-order Fisher information
$\mathbb{I}(\theta) = \sum_{m \in \Omega} p(m; \theta) (\partial_\theta \log p(m; \theta))^2$
of a discrete parameterized probability mass function (Def. 1). -/
noncomputable def discreteFirstFisherInfo (p : Ω → ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ m : Ω, p m θ * (deriv (fun t ↦ Real.log (p m t)) θ) ^ 2

lemma discreteFirstFisherInfo_def (p : Ω → ℝ → ℝ) (θ : ℝ) :
    discreteFirstFisherInfo p θ =
      ∑ m : Ω, p m θ * (deriv (fun t ↦ Real.log (p m t)) θ) ^ 2 := by
  unfold discreteFirstFisherInfo
  rfl

/-- Second-order Fisher information
$\mathbb{II}(\theta) = -\sum_{m \in \Omega} p(m; \theta) \partial_\theta^2 \log p(m; \theta)$
of a discrete parameterized probability mass function (Def. 2). -/
noncomputable def discreteSecondFisherInfo (p : Ω → ℝ → ℝ) (θ : ℝ) : ℝ :=
  -∑ m : Ω, p m θ * deriv (deriv (fun t ↦ Real.log (p m t))) θ

lemma discreteSecondFisherInfo_def (p : Ω → ℝ → ℝ) (θ : ℝ) :
    discreteSecondFisherInfo p θ =
      -∑ m : Ω, p m θ * deriv (deriv (fun t ↦ Real.log (p m t))) θ := by
  unfold discreteSecondFisherInfo
  rfl

/-- Classical Bartlett / Fisher information equality $\mathbb{I}(\theta) = \mathbb{II}(\theta)$
for any smooth positive discrete family $p(m; t)$ normalized to
$\sum_{m \in \Omega} p(m; t) = 1$. -/
theorem discreteFirstFisherInfo_eq_second {p : Ω → ℝ → ℝ} {p' p'' : Ω → ℝ → ℝ} {θ : ℝ}
    (hpos : ∀ m : Ω, ∀ t : ℝ, 0 < p m t)
    (hsum : ∀ t : ℝ, ∑ m : Ω, p m t = 1)
    (hp' : ∀ m : Ω, ∀ t : ℝ, HasDerivAt (p m) (p' m t) t)
    (hp'' : ∀ m : Ω, HasDerivAt (p' m) (p'' m θ) θ) :
    discreteFirstFisherInfo p θ = discreteSecondFisherInfo p θ := by
  have hlog1 : ∀ m : Ω, deriv (fun t ↦ Real.log (p m t)) = fun t ↦ p' m t / p m t := by
    intro m
    ext t
    exact ((hp' m t).log (hpos m t).ne').deriv
  have hlog2 : ∀ m : Ω,
      deriv (deriv (fun t ↦ Real.log (p m t))) θ =
        (p'' m θ * p m θ - p' m θ * p' m θ) / (p m θ) ^ 2 := by
    intro m
    rw [hlog1 m]
    exact ((hp'' m).div (hp' m θ) (hpos m θ).ne').deriv
  have hsum_p' : ∑ m : Ω, p' m θ = 0 := by
    have hd : HasDerivAt (fun t ↦ ∑ m : Ω, p m t) (∑ m : Ω, p' m θ) θ :=
      HasDerivAt.fun_sum (fun m _ ↦ hp' m θ)
    have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 θ := hasDerivAt_const θ 1
    have heq : (fun t ↦ ∑ m : Ω, p m t) = fun _ ↦ (1 : ℝ) := funext hsum
    rw [heq] at hd
    exact hd.unique hconst
  have hsum_p'' : ∑ m : Ω, p'' m θ = 0 := by
    have hd : HasDerivAt (fun t ↦ ∑ m : Ω, p' m t) (∑ m : Ω, p'' m θ) θ :=
      HasDerivAt.fun_sum (fun m _ ↦ hp'' m)
    have hconst : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 θ := hasDerivAt_const θ 0
    have heq : (fun t ↦ ∑ m : Ω, p' m t) = fun _ ↦ (0 : ℝ) := by
      ext t
      have hd_t : HasDerivAt (fun s ↦ ∑ m : Ω, p m s) (∑ m : Ω, p' m t) t :=
        HasDerivAt.fun_sum (fun m _ ↦ hp' m t)
      have hc_t : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t 1
      have heq1 : (fun s ↦ ∑ m : Ω, p m s) = fun _ ↦ (1 : ℝ) := funext hsum
      rw [heq1] at hd_t
      exact hd_t.unique hc_t
    rw [heq] at hd
    exact hd.unique hconst
  rw [discreteFirstFisherInfo_def, discreteSecondFisherInfo_def]
  simp_rw [hlog2, hlog1]
  have hterm : ∀ m : Ω,
      p m θ * ((p'' m θ * p m θ - p' m θ * p' m θ) / (p m θ) ^ 2) =
        p'' m θ - p m θ * (p' m θ / p m θ) ^ 2 := by
    intro m
    have hp0 : p m θ ≠ 0 := (hpos m θ).ne'
    field_simp [hp0]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, hsum_p'', zero_sub, neg_neg]

end GeneralDiscreteFisher

section PottsObservedFisher

variable {V : Type*} [Fintype V] {q : ℕ}

/-- Local first-order observed Fisher information
$\Phi_i(\beta) = [\frac{\partial}{\partial \beta} \log p(x_i \mid \eta_i, \beta)]^2$ at node $i$
(Eq. 9). -/
noncomputable def localFirstFisher (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) : ℝ :=
  (deriv (fun t ↦ Real.log (pottsLocalCondProb G x i t (x i))) β) ^ 2

lemma localFirstFisher_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    localFirstFisher G x i β =
      (deriv (fun t ↦ Real.log (pottsLocalCondProb G x i t (x i))) β) ^ 2 := by
  unfold localFirstFisher
  rfl

/-- Local second-order observed Fisher information
$\Psi_i(\beta) = -\frac{\partial^2}{\partial \beta^2} \log p(x_i \mid \eta_i, \beta)$ at node $i$
(Eq. 10). -/
noncomputable def localSecondFisher (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) : ℝ :=
  -deriv (deriv (fun t ↦ Real.log (pottsLocalCondProb G x i t (x i)))) β

lemma localSecondFisher_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    localSecondFisher G x i β =
      -deriv (deriv (fun t ↦ Real.log (pottsLocalCondProb G x i t (x i)))) β := by
  unfold localSecondFisher
  rfl

/-- Network-averaged first-order observed Fisher information
$\Phi(\beta) = \frac{1}{|V|} \sum_{i \in V} \Phi_i(\beta)$ (Eq. 7). -/
noncomputable def avgFirstFisher (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ i : V, localFirstFisher G x i β

lemma avgFirstFisher_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) :
    avgFirstFisher G x β = (1 / (Fintype.card V : ℝ)) * ∑ i : V, localFirstFisher G x i β := by
  unfold avgFirstFisher
  rfl

/-- Network-averaged second-order observed Fisher information
$\Psi(\beta) = \frac{1}{|V|} \sum_{i \in V} \Psi_i(\beta)$ (Eq. 8). -/
noncomputable def avgSecondFisher (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ i : V, localSecondFisher G x i β

lemma avgSecondFisher_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) :
    avgSecondFisher G x β = (1 / (Fintype.card V : ℝ)) * ∑ i : V, localSecondFisher G x i β := by
  unfold avgSecondFisher
  rfl

/-- First derivative of $\log p(x_i \mid \eta_i, \beta)$ with respect to $\beta$ (Eqs. 11–12). -/
theorem hasDerivAt_log_pottsLocalCondProb [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    HasDerivAt (fun t ↦ Real.log (pottsLocalCondProb G x i t (x i)))
      ((∑ l : Fin q, ((neighborLabelCount G x i (x i) : ℝ) -
          (neighborLabelCount G x i l : ℝ)) *
        Real.exp (β * (neighborLabelCount G x i l : ℝ))) /
        pottsPartitionFn G x i β) β := by
  have hfun : (fun t ↦ Real.log (pottsLocalCondProb G x i t (x i))) =
      fun t ↦ t * (neighborLabelCount G x i (x i) : ℝ) -
        Real.log (pottsPartitionFn G x i t) := by
    ext t
    rw [pottsLocalCondProb_def,
      Real.log_div (Real.exp_pos _).ne' (pottsPartitionFn_pos G x i t).ne',
      Real.log_exp]
  rw [hfun]
  have hlin : HasDerivAt (fun t ↦ t * (neighborLabelCount G x i (x i) : ℝ))
      (neighborLabelCount G x i (x i) : ℝ) β := by
    simpa using (hasDerivAt_id β).mul_const (neighborLabelCount G x i (x i) : ℝ)
  have hlog := (hasDerivAt_pottsPartitionFn G x i β).log
    (pottsPartitionFn_pos G x i β).ne'
  convert hlin.sub hlog using 1
  have hZ0 : pottsPartitionFn G x i β ≠ 0 := (pottsPartitionFn_pos G x i β).ne'
  have hnum :
      (neighborLabelCount G x i (x i) : ℝ) * pottsPartitionFn G x i β -
        ∑ l : Fin q, (neighborLabelCount G x i l : ℝ) *
          Real.exp (β * (neighborLabelCount G x i l : ℝ)) =
      ∑ l : Fin q, ((neighborLabelCount G x i (x i) : ℝ) -
          (neighborLabelCount G x i l : ℝ)) *
        Real.exp (β * (neighborLabelCount G x i l : ℝ)) := by
    rw [pottsPartitionFn_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [← hnum]
  field_simp [hZ0]
  simp only [mul_comm β]

/-- Single-sum expansion of $\Phi_i(\beta)$ (Eqs. 11–12). -/
theorem localFirstFisher_eq_single_sum [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    localFirstFisher G x i β =
      ((∑ l : Fin q, ((neighborLabelCount G x i (x i) : ℝ) -
          (neighborLabelCount G x i l : ℝ)) *
        Real.exp (β * (neighborLabelCount G x i l : ℝ))) /
        pottsPartitionFn G x i β) ^ 2 := by
  rw [localFirstFisher_def, (hasDerivAt_log_pottsLocalCondProb G x i β).deriv]

/-- Double-sum expansion of $\Phi_i(\beta)$ (Eq. 13). -/
theorem localFirstFisher_eq_double_sum [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    localFirstFisher G x i β =
      (∑ l : Fin q, ∑ k : Fin q,
        ((neighborLabelCount G x i (x i) : ℝ) - (neighborLabelCount G x i l : ℝ)) *
        ((neighborLabelCount G x i (x i) : ℝ) - (neighborLabelCount G x i k : ℝ)) *
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ)))) /
      (∑ l : Fin q, ∑ k : Fin q,
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ)))) := by
  rw [localFirstFisher_eq_single_sum, div_pow, sq, sq, pottsPartitionFn_def,
    Finset.sum_mul_sum, Finset.sum_mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_add, Real.exp_add]
    ring
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_add, Real.exp_add]

/-- Local first-order observed Fisher information $\Phi_i(\beta)$ is always non-negative. -/
theorem localFirstFisher_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    0 ≤ localFirstFisher G x i β := by
  rw [localFirstFisher_def]
  exact sq_nonneg _

private noncomputable def pottsFirstMomentNumer (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) : ℝ :=
  ∑ l : Fin q, (neighborLabelCount G x i l : ℝ) *
    Real.exp (β * (neighborLabelCount G x i l : ℝ))

private theorem hasDerivAt_pottsFirstMomentNumer (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    HasDerivAt (pottsFirstMomentNumer G x i)
      (∑ l : Fin q, (neighborLabelCount G x i l : ℝ) ^ 2 *
        Real.exp (β * (neighborLabelCount G x i l : ℝ))) β := by
  have h1 : ∀ l ∈ (Finset.univ : Finset (Fin q)),
      HasDerivAt (fun t ↦ (neighborLabelCount G x i l : ℝ) *
          Real.exp (t * (neighborLabelCount G x i l : ℝ)))
        ((neighborLabelCount G x i l : ℝ) ^ 2 *
          Real.exp (β * (neighborLabelCount G x i l : ℝ))) β := by
    intro l _
    have hexp : HasDerivAt (fun t ↦ Real.exp (t * (neighborLabelCount G x i l : ℝ)))
        (Real.exp (β * (neighborLabelCount G x i l : ℝ)) *
          (neighborLabelCount G x i l : ℝ)) β := by
      simpa using ((hasDerivAt_id β).mul_const (neighborLabelCount G x i l : ℝ)).exp
    convert hexp.const_mul (neighborLabelCount G x i l : ℝ) using 1
    ring
  have hsum := HasDerivAt.fun_sum h1
  convert hsum using 1
  ext t
  unfold pottsFirstMomentNumer
  rfl

/-- Double-sum expansion of the local second-order observed Fisher information $\Psi_i(\beta)$
(Eqs. 15–16). -/
theorem localSecondFisher_eq_double_sum [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    localSecondFisher G x i β =
      (∑ l : Fin q, ∑ k : Fin q,
        ((neighborLabelCount G x i l : ℝ) ^ 2 -
          (neighborLabelCount G x i l : ℝ) * (neighborLabelCount G x i k : ℝ)) *
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ)))) /
      (∑ l : Fin q, ∑ k : Fin q,
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ)))) := by
  have hd1 : deriv (fun t ↦ Real.log (pottsLocalCondProb G x i t (x i))) =
      fun t ↦ (neighborLabelCount G x i (x i) : ℝ) -
        pottsFirstMomentNumer G x i t / pottsPartitionFn G x i t := by
    ext t
    have hfun : (fun s ↦ Real.log (pottsLocalCondProb G x i s (x i))) =
        fun s ↦ s * (neighborLabelCount G x i (x i) : ℝ) -
          Real.log (pottsPartitionFn G x i s) := by
      ext s
      rw [pottsLocalCondProb_def,
        Real.log_div (Real.exp_pos _).ne' (pottsPartitionFn_pos G x i s).ne',
        Real.log_exp]
    rw [hfun]
    have hlin : HasDerivAt (fun s ↦ s * (neighborLabelCount G x i (x i) : ℝ))
        (neighborLabelCount G x i (x i) : ℝ) t := by
      simpa using (hasDerivAt_id t).mul_const (neighborLabelCount G x i (x i) : ℝ)
    have hlog := (hasDerivAt_pottsPartitionFn G x i t).log
      (pottsPartitionFn_pos G x i t).ne'
    exact (hlin.sub hlog).deriv
  have hd2 : HasDerivAt (deriv (fun t ↦ Real.log (pottsLocalCondProb G x i t (x i))))
      (-(((∑ l : Fin q, (neighborLabelCount G x i l : ℝ) ^ 2 *
          Real.exp (β * (neighborLabelCount G x i l : ℝ))) * pottsPartitionFn G x i β -
          pottsFirstMomentNumer G x i β * pottsFirstMomentNumer G x i β) /
        (pottsPartitionFn G x i β) ^ 2)) β := by
    rw [hd1]
    have hq := (hasDerivAt_pottsFirstMomentNumer G x i β).div
      (hasDerivAt_pottsPartitionFn G x i β) (pottsPartitionFn_pos G x i β).ne'
    convert (hasDerivAt_const β (neighborLabelCount G x i (x i) : ℝ)).sub hq using 1
    simp [pottsFirstMomentNumer]
  rw [localSecondFisher_def, hd2.deriv, neg_neg, sq, pottsPartitionFn_def,
    pottsFirstMomentNumer, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_add, Real.exp_add]
    ring
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_add, Real.exp_add]

/-- Symmetrized variance form of $\Psi_i(\beta)$ showing each numerator pair contributes
$\frac{1}{2}(U_i(\ell) - U_i(k))^2 \exp(\beta(U_i(\ell) + U_i(k)))$. -/
theorem localSecondFisher_eq_half_sq_sum [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    localSecondFisher G x i β =
      ((1 / 2 : ℝ) * ∑ l : Fin q, ∑ k : Fin q,
        ((neighborLabelCount G x i l : ℝ) - (neighborLabelCount G x i k : ℝ)) ^ 2 *
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ)))) /
      (∑ l : Fin q, ∑ k : Fin q,
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ)))) := by
  rw [localSecondFisher_eq_double_sum]
  congr 1
  have hswap : (∑ l : Fin q, ∑ k : Fin q,
      ((neighborLabelCount G x i l : ℝ) ^ 2 -
        (neighborLabelCount G x i l : ℝ) * (neighborLabelCount G x i k : ℝ)) *
      Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
        (neighborLabelCount G x i k : ℝ)))) =
    (∑ l : Fin q, ∑ k : Fin q,
      ((neighborLabelCount G x i k : ℝ) ^ 2 -
        (neighborLabelCount G x i k : ℝ) * (neighborLabelCount G x i l : ℝ)) *
      Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
        (neighborLabelCount G x i k : ℝ)))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm (neighborLabelCount G x i l : ℝ) (neighborLabelCount G x i k : ℝ)]
  linarith [show (∑ l : Fin q, ∑ k : Fin q,
      ((neighborLabelCount G x i l : ℝ) - (neighborLabelCount G x i k : ℝ)) ^ 2 *
      Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
        (neighborLabelCount G x i k : ℝ)))) =
    (∑ l : Fin q, ∑ k : Fin q,
      ((neighborLabelCount G x i l : ℝ) ^ 2 -
        (neighborLabelCount G x i l : ℝ) * (neighborLabelCount G x i k : ℝ)) *
      Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
        (neighborLabelCount G x i k : ℝ)))) +
    (∑ l : Fin q, ∑ k : Fin q,
      ((neighborLabelCount G x i k : ℝ) ^ 2 -
        (neighborLabelCount G x i k : ℝ) * (neighborLabelCount G x i l : ℝ)) *
      Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
        (neighborLabelCount G x i k : ℝ)))) by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring]

/-- Local second-order observed Fisher information $\Psi_i(\beta)$ is always non-negative. -/
theorem localSecondFisher_nonneg [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    0 ≤ localSecondFisher G x i β := by
  rw [localSecondFisher_eq_half_sq_sum]
  apply div_nonneg
  · apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  · exact Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ (Real.exp_pos _).le

/-- $\Psi_i(\beta) = 0$ holds if and only if all labels $\ell, k$ have identical neighbor counts
$U_i(\ell) = U_i(k)$ at node $i$. -/
theorem localSecondFisher_eq_zero_iff [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    localSecondFisher G x i β = 0 ↔
      ∀ l k : Fin q, neighborLabelCount G x i l = neighborLabelCount G x i k := by
  rw [localSecondFisher_eq_half_sq_sum]
  have hden : 0 < ∑ l : Fin q, ∑ k : Fin q,
      Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
        (neighborLabelCount G x i k : ℝ))) :=
    Finset.sum_pos (fun l _ ↦ Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty)
      Finset.univ_nonempty
  rw [div_eq_zero_iff, or_iff_left hden.ne', mul_eq_zero, or_iff_right (by norm_num)]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  constructor
  · intro h l k
    have hlk := h l (Finset.mem_univ l)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k' _ ↦
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)] at hlk
    have h0 := hlk k (Finset.mem_univ k)
    rcases mul_eq_zero.mp h0 with hsq | hexp
    · have hsub : (neighborLabelCount G x i l : ℝ) - (neighborLabelCount G x i k : ℝ) = 0 :=
        sq_eq_zero_iff.mp hsq
      exact Nat.cast_injective (sub_eq_zero.mp hsub)
    · exact absurd hexp (Real.exp_pos _).ne'
  · intro h l _
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [h l k]

/-- Sufficiency of uniform local neighbor label counts (Eq. 21): if $U_i(\ell) = U_i(x_i)$ for
all $\ell$, then both $\Phi_i(\beta)$ and $\Psi_i(\beta)$ vanish, so
$\Phi_i(\beta) = \Psi_i(\beta)$. -/
theorem localFirstFisher_eq_localSecondFisher_of_uniform [NeZero q]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin q) (i : V) (β : ℝ)
    (hunif : ∀ l : Fin q, neighborLabelCount G x i l = neighborLabelCount G x i (x i)) :
    localFirstFisher G x i β = localSecondFisher G x i β := by
  have h1 : localFirstFisher G x i β = 0 := by
    rw [localFirstFisher_eq_single_sum]
    simp [hunif]
  have h2 : localSecondFisher G x i β = 0 := by
    rw [localSecondFisher_eq_zero_iff]
    intro l k
    rw [hunif l, hunif k]
  rw [h1, h2]

end PottsObservedFisher

end Papers.arxiv_2406_17144

end
