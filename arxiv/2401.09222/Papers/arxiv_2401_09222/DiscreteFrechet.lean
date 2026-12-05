module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunchen Tsai, Shingyu Leung, "Local
   Trajectory Variation Exponent (LTVE) for Visualizing Dynamical Systems", arXiv:2401.09222,
   https://arxiv.org/abs/2401.09222. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09222.Defs

/-!
# Discrete Fréchet Distance on Sampled Trajectories

Formalizes the discrete Fréchet distance of Section 3.6.2 (`content.tex:293-303`) of Tsai and
Leung, *Local Trajectory Variation Exponent (LTVE) for Visualizing Dynamical Systems*
(`arXiv:2401.09222`):

- `IsDiscreteCoupling`: admissible non-decreasing couplings between two $k$-discrete
  trajectories including horizontal, vertical, and diagonal advances.
- `discreteFrechetDist`: discrete Fréchet distance $d_{F_\Delta}(\Psi_{\Delta,1},
  \Psi_{\Delta,2})$, proving nonnegativity, self-vanishing, symmetry, and the triangle
  inequality (`discreteFrechetDist_triangle` via strong-induction coupling merging).
- `IsStutterFree` and `isTrajectoryMetric_discreteFrechetDist_stutterFree`: strict trajectory
  metric property on stutter-free discrete trajectories (Eiter and Mannila 1994).
- Counterexamples `discreteFrechetDist_stutter_counterexample` ($\Psi_1 = (0,0,1,1)$ vs.
  $\Psi_2 = (0,1,1,1)$) and `axisOnlyCoupling_self_ne_zero` (necessity of diagonal steps).

## Main declarations

- `IsDiscreteCoupling`, `discreteFrechetDist`, `discreteFrechetDist_triangle`.
- `IsStutterFree`, `isTrajectoryMetric_discreteFrechetDist_stutterFree`,
  `isTrajectoryMetric_discreteFrechetDist_stutterFree_succ`.
- `discreteFrechetDist_stutter_counterexample`, `IsAxisOnlyDiscreteCoupling`,
  `axisOnlyCoupling_self_ne_zero`.

## Source correspondence

- `content.tex`:
  Section 3.6.2 (`content.tex:293-303`, Discrete Fréchet Distance).
-/

public section

open Set

namespace Papers.arxiv_2401_09222

section DiscreteFrechet

/-- Discrete coupling between two $k$-discrete trajectories (`content.tex:296-298`), including the
diagonal advance step $(a_{j+1} = a_j + 1 \land b_{j+1} = b_j + 1)$ required so that
$d_{F_\Delta}(\Psi_\Delta, \Psi_\Delta) = 0$. -/
def IsDiscreteCoupling (k m : ℕ) (a b : Fin (m + 1) → Fin k) : Prop :=
  ∃ hk : 0 < k,
    a 0 = ⟨0, hk⟩ ∧ b 0 = ⟨0, hk⟩ ∧
    a (Fin.last m) = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ∧
    b (Fin.last m) = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ∧
    ∀ j : Fin m,
      ((a j.succ).1 = (a j.castSucc).1 + 1 ∧ b j.succ = b j.castSucc) ∨
      (a j.succ = a j.castSucc ∧ (b j.succ).1 = (b j.castSucc).1 + 1) ∨
      ((a j.succ).1 = (a j.castSucc).1 + 1 ∧ (b j.succ).1 = (b j.castSucc).1 + 1)

/-- Discrete Fréchet distance $d_{F_\Delta}(\Psi_{\Delta,1}, \Psi_{\Delta,2})$
(`content.tex:301-302`). -/
@[expose] noncomputable def discreteFrechetDist {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (Ψ₁ Ψ₂ : Fin k → E) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (a b : Fin (m + 1) → Fin k),
    IsDiscreteCoupling k m a b ∧ ∀ j : Fin (m + 1), dist (Ψ₁ (a j)) (Ψ₂ (b j)) ≤ r}

theorem discreteFrechetDist_def {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (Ψ₁ Ψ₂ : Fin k → E) :
    discreteFrechetDist Ψ₁ Ψ₂ =
      sInf {r : ℝ | ∃ (m : ℕ) (a b : Fin (m + 1) → Fin k),
        IsDiscreteCoupling k m a b ∧ ∀ j : Fin (m + 1), dist (Ψ₁ (a j)) (Ψ₂ (b j)) ≤ r} := rfl

theorem isDiscreteCoupling_diag {k : ℕ} (hk : 1 ≤ k) :
    IsDiscreteCoupling k (k - 1)
      (Fin.cast (Nat.sub_add_cancel hk)) (Fin.cast (Nat.sub_add_cancel hk)) := by
  refine ⟨by omega, ?_, ?_, ?_, ?_, fun j ↦ Or.inr (Or.inr ⟨by simp, by simp⟩)⟩ <;>
  · ext; simp

theorem discreteFrechetDist_nonneg {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (Ψ₁ Ψ₂ : Fin k → E) : 0 ≤ discreteFrechetDist Ψ₁ Ψ₂ := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨m, a, b, _, hr⟩
  exact le_trans dist_nonneg (hr 0)

theorem discreteFrechetDist_self {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (hk : 1 ≤ k) (Ψ : Fin k → E) : discreteFrechetDist Ψ Ψ = 0 := by
  refine le_antisymm ?_ (discreteFrechetDist_nonneg Ψ Ψ)
  refine csInf_le ⟨0, ?_⟩
    ⟨k - 1, Fin.cast (Nat.sub_add_cancel hk), Fin.cast (Nat.sub_add_cancel hk),
      isDiscreteCoupling_diag hk, fun j ↦ by simp⟩
  rintro r ⟨m, a, b, _, hr⟩
  exact le_trans dist_nonneg (hr 0)

theorem discreteFrechetDist_symm {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (Ψ₁ Ψ₂ : Fin k → E) :
    discreteFrechetDist Ψ₁ Ψ₂ = discreteFrechetDist Ψ₂ Ψ₁ := by
  simp only [discreteFrechetDist_def]
  congr 1; ext r
  constructor <;>
  · rintro ⟨m, a, b, ⟨hk, ha0, hb0, halast, hblast, hstep⟩, hr⟩
    refine ⟨m, b, a, ⟨hk, hb0, ha0, hblast, halast, fun j ↦ ?_⟩, fun j ↦ ?_⟩
    · rcases hstep j with h1 | h2 | h3
      · exact Or.inr (Or.inl ⟨h1.2, h1.1⟩)
      · exact Or.inl ⟨h2.2, h2.1⟩
      · exact Or.inr (Or.inr ⟨h3.2, h3.1⟩)
    · rw [dist_comm]; exact hr j

private theorem discreteFrechetDist_bddBelow {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (Ψ₁ Ψ₂ : Fin k → E) :
    BddBelow {r : ℝ | ∃ (m : ℕ) (a b : Fin (m + 1) → Fin k),
      IsDiscreteCoupling k m a b ∧ ∀ j : Fin (m + 1), dist (Ψ₁ (a j)) (Ψ₂ (b j)) ≤ r} :=
  ⟨0, by rintro r ⟨m, a, b, _, hr⟩; exact le_trans dist_nonneg (hr 0)⟩

private theorem discreteFrechetDist_nonempty {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (hk : 1 ≤ k) (Ψ₁ Ψ₂ : Fin k → E) :
    {r : ℝ | ∃ (m : ℕ) (a b : Fin (m + 1) → Fin k),
      IsDiscreteCoupling k m a b ∧ ∀ j : Fin (m + 1), dist (Ψ₁ (a j)) (Ψ₂ (b j)) ≤ r}.Nonempty := by
  let a := Fin.cast (Nat.sub_add_cancel hk)
  refine ⟨Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ dist (Ψ₁ (a j)) (Ψ₂ (a j))),
    k - 1, a, a, isDiscreteCoupling_diag hk, fun j ↦ ?_⟩
  exact Finset.le_sup' (fun j ↦ dist (Ψ₁ (a j)) (Ψ₂ (a j))) (Finset.mem_univ j)

private theorem merge_discrete_couplings {E : Type*} [PseudoMetricSpace E]
    {k m₁ m₂ : ℕ} {Ψ₁ Ψ₂ Ψ₃ : Fin k → E}
    {a₁ b₁ : Fin (m₁ + 1) → Fin k} {a₂ b₂ : Fin (m₂ + 1) → Fin k}
    (hc₁ : IsDiscreteCoupling k m₁ a₁ b₁) (hc₂ : IsDiscreteCoupling k m₂ a₂ b₂)
    {r₁ r₂ : ℝ}
    (hr₁ : ∀ s : Fin (m₁ + 1), dist (Ψ₁ (a₁ s)) (Ψ₂ (b₁ s)) ≤ r₁)
    (hr₂ : ∀ t : Fin (m₂ + 1), dist (Ψ₂ (a₂ t)) (Ψ₃ (b₂ t)) ≤ r₂) :
    ∃ (m : ℕ) (a b : Fin (m + 1) → Fin k),
      IsDiscreteCoupling k m a b ∧ ∀ u : Fin (m + 1), dist (Ψ₁ (a u)) (Ψ₃ (b u)) ≤ r₁ + r₂ := by
  rcases hc₁ with ⟨_, ha₁0, hb₁0, ha₁last, hb₁last, hstep₁⟩
  rcases hc₂ with ⟨_, ha₂0, hb₂0, ha₂last, hb₂last, hstep₂⟩
  have hmain : ∀ (d i j : ℕ) (hi : i ≤ m₁) (hj : j ≤ m₂),
      (m₁ - i) + (m₂ - j) = d →
      b₁ ⟨i, Nat.lt_succ_of_le hi⟩ = a₂ ⟨j, Nat.lt_succ_of_le hj⟩ →
      ∃ (m : ℕ) (a b : Fin (m + 1) → Fin k),
        a 0 = a₁ ⟨i, Nat.lt_succ_of_le hi⟩ ∧
        b 0 = b₂ ⟨j, Nat.lt_succ_of_le hj⟩ ∧
        a (Fin.last m) = ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∧
        b (Fin.last m) = ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∧
        (∀ s : Fin m,
          ((a s.succ).1 = (a s.castSucc).1 + 1 ∧ b s.succ = b s.castSucc) ∨
          (a s.succ = a s.castSucc ∧ (b s.succ).1 = (b s.castSucc).1 + 1) ∨
          ((a s.succ).1 = (a s.castSucc).1 + 1 ∧ (b s.succ).1 = (b s.castSucc).1 + 1)) ∧
        ∀ u : Fin (m + 1), dist (Ψ₁ (a u)) (Ψ₃ (b u)) ≤ r₁ + r₂ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hi hj hd heq
      by_cases hdone : i = m₁ ∧ j = m₂
      · rcases hdone with ⟨rfl, rfl⟩
        have heq' : b₁ (Fin.last i) = a₂ (Fin.last j) := heq
        refine ⟨0, fun _ ↦ a₁ (Fin.last i), fun _ ↦ b₂ (Fin.last j),
          rfl, rfl, ha₁last, hb₂last, fun s ↦ Fin.elim0 s, fun _ ↦ ?_⟩
        calc dist (Ψ₁ (a₁ (Fin.last i))) (Ψ₃ (b₂ (Fin.last j)))
          _ ≤ dist (Ψ₁ (a₁ (Fin.last i))) (Ψ₂ (b₁ (Fin.last i))) +
                dist (Ψ₂ (b₁ (Fin.last i))) (Ψ₃ (b₂ (Fin.last j))) := dist_triangle _ _ _
          _ = dist (Ψ₁ (a₁ (Fin.last i))) (Ψ₂ (b₁ (Fin.last i))) +
                dist (Ψ₂ (a₂ (Fin.last j))) (Ψ₃ (b₂ (Fin.last j))) := by rw [heq']
          _ ≤ r₁ + r₂ := add_le_add (hr₁ _) (hr₂ _)
      · have hstep_dist : dist (Ψ₁ (a₁ ⟨i, Nat.lt_succ_of_le hi⟩))
            (Ψ₃ (b₂ ⟨j, Nat.lt_succ_of_le hj⟩)) ≤ r₁ + r₂ := by
          calc dist (Ψ₁ (a₁ ⟨i, Nat.lt_succ_of_le hi⟩)) (Ψ₃ (b₂ ⟨j, Nat.lt_succ_of_le hj⟩))
            _ ≤ dist (Ψ₁ (a₁ ⟨i, Nat.lt_succ_of_le hi⟩)) (Ψ₂ (b₁ ⟨i, Nat.lt_succ_of_le hi⟩)) +
                  dist (Ψ₂ (a₂ ⟨j, Nat.lt_succ_of_le hj⟩)) (Ψ₃ (b₂ ⟨j, Nat.lt_succ_of_le hj⟩)) := by
                rw [← heq]; exact dist_triangle _ _ _
            _ ≤ r₁ + r₂ := add_le_add (hr₁ _) (hr₂ _)
        by_cases hcase1 : ∃ hi_lt : i < m₁,
            b₁ ⟨i + 1, Nat.lt_succ_of_le hi_lt⟩ = b₁ ⟨i, Nat.lt_succ_of_le hi⟩
        · rcases hcase1 with ⟨hi_lt, hb1_same⟩
          have ha1_inc : (a₁ ⟨i + 1, Nat.lt_succ_of_le hi_lt⟩).1 =
              (a₁ ⟨i, Nat.lt_succ_of_le hi⟩).1 + 1 := by
            rcases hstep₁ ⟨i, hi_lt⟩ with h1 | h2 | h3
            · exact h1.1
            · exfalso
              have hval := congrArg Fin.val hb1_same
              change (b₁ (⟨i, hi_lt⟩ : Fin m₁).succ).1 =
                (b₁ (⟨i, hi_lt⟩ : Fin m₁).castSucc).1 at hval
              omega
            · exact h3.1
          obtain ⟨m', a', b', ha0, hb0, halast, hblast, hstep', hdist'⟩ :=
            ih ((m₁ - (i + 1)) + (m₂ - j)) (by omega) (i + 1) j hi_lt hj rfl
              (hb1_same.trans heq)
          refine ⟨m' + 1, Fin.cons (a₁ ⟨i, Nat.lt_succ_of_le hi⟩) a',
            Fin.cons (b₂ ⟨j, Nat.lt_succ_of_le hj⟩) b', rfl, rfl, halast, hblast,
            fun s ↦ ?_, fun u ↦ Fin.cases hstep_dist hdist' u⟩
          refine Fin.cases ?_ (fun s' ↦ hstep' s') s
          left
          simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_one,
            ha0, hb0, and_true]
          exact ha1_inc
        · by_cases hcase2 : ∃ hj_lt : j < m₂,
              a₂ ⟨j + 1, Nat.lt_succ_of_le hj_lt⟩ = a₂ ⟨j, Nat.lt_succ_of_le hj⟩
          · rcases hcase2 with ⟨hj_lt, ha2_same⟩
            have hb2_inc : (b₂ ⟨j + 1, Nat.lt_succ_of_le hj_lt⟩).1 =
                (b₂ ⟨j, Nat.lt_succ_of_le hj⟩).1 + 1 := by
              rcases hstep₂ ⟨j, hj_lt⟩ with h1 | h2 | h3
              · exfalso
                have hval := congrArg Fin.val ha2_same
                change (a₂ (⟨j, hj_lt⟩ : Fin m₂).succ).1 =
                  (a₂ (⟨j, hj_lt⟩ : Fin m₂).castSucc).1 at hval
                omega
              · exact h2.2
              · exact h3.2
            obtain ⟨m', a', b', ha0, hb0, halast, hblast, hstep', hdist'⟩ :=
              ih ((m₁ - i) + (m₂ - (j + 1))) (by omega) i (j + 1) hi hj_lt rfl
                (heq.trans ha2_same.symm)
            refine ⟨m' + 1, Fin.cons (a₁ ⟨i, Nat.lt_succ_of_le hi⟩) a',
              Fin.cons (b₂ ⟨j, Nat.lt_succ_of_le hj⟩) b', rfl, rfl, halast, hblast,
              fun s ↦ ?_, fun u ↦ Fin.cases hstep_dist hdist' u⟩
            refine Fin.cases ?_ (fun s' ↦ hstep' s') s
            right; left
            simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_one,
              ha0, hb0, true_and]
            exact hb2_inc
          · have hi_lt : i < m₁ := by
              by_contra hge
              have him : i = m₁ := by omega
              have hj_lt : j < m₂ := by omega
              have ha2_top : (a₂ ⟨j, Nat.lt_succ_of_le hj⟩).1 = k - 1 := by
                have h1 : b₁ (Fin.last m₁) = a₂ ⟨j, Nat.lt_succ_of_le hj⟩ := by subst him; exact heq
                rw [hb₁last] at h1; exact (congrArg Fin.val h1).symm
              have ha2_next_le : (a₂ ⟨j + 1, Nat.lt_succ_of_le hj_lt⟩).1 ≤ k - 1 :=
                Nat.le_sub_one_of_lt (a₂ _).2
              rcases hstep₂ ⟨j, hj_lt⟩ with h1 | h2 | h3
              · have := h1.1; change (a₂ ⟨j + 1, _⟩).1 = (a₂ ⟨j, _⟩).1 + 1 at this; omega
              · exact hcase2 ⟨hj_lt, h2.1⟩
              · have := h3.1; change (a₂ ⟨j + 1, _⟩).1 = (a₂ ⟨j, _⟩).1 + 1 at this; omega
            have hj_lt : j < m₂ := by
              by_contra hge
              have hjm : j = m₂ := by omega
              have hb1_top : (b₁ ⟨i, Nat.lt_succ_of_le hi⟩).1 = k - 1 := by
                have h1 : b₁ ⟨i, Nat.lt_succ_of_le hi⟩ = a₂ (Fin.last m₂) := by subst hjm; exact heq
                rw [ha₂last] at h1; exact congrArg Fin.val h1
              have hb1_next_le : (b₁ ⟨i + 1, Nat.lt_succ_of_le hi_lt⟩).1 ≤ k - 1 :=
                Nat.le_sub_one_of_lt (b₁ _).2
              rcases hstep₁ ⟨i, hi_lt⟩ with h1 | h2 | h3
              · exact hcase1 ⟨hi_lt, h1.2⟩
              · have := h2.2; change (b₁ ⟨i + 1, _⟩).1 = (b₁ ⟨i, _⟩).1 + 1 at this; omega
              · have := h3.2; change (b₁ ⟨i + 1, _⟩).1 = (b₁ ⟨i, _⟩).1 + 1 at this; omega
            have hb1_inc : (b₁ ⟨i + 1, Nat.lt_succ_of_le hi_lt⟩).1 =
                (b₁ ⟨i, Nat.lt_succ_of_le hi⟩).1 + 1 := by
              rcases hstep₁ ⟨i, hi_lt⟩ with h1 | h2 | h3
              · exact absurd ⟨hi_lt, h1.2⟩ hcase1
              · exact h2.2
              · exact h3.2
            have ha2_inc : (a₂ ⟨j + 1, Nat.lt_succ_of_le hj_lt⟩).1 =
                (a₂ ⟨j, Nat.lt_succ_of_le hj⟩).1 + 1 := by
              rcases hstep₂ ⟨j, hj_lt⟩ with h1 | h2 | h3
              · exact h1.1
              · exact absurd ⟨hj_lt, h2.1⟩ hcase2
              · exact h3.1
            have heq_next : b₁ ⟨i + 1, Nat.lt_succ_of_le hi_lt⟩ =
                a₂ ⟨j + 1, Nat.lt_succ_of_le hj_lt⟩ := by
              ext; have hv := congrArg Fin.val heq; omega
            obtain ⟨m', a', b', ha0, hb0, halast, hblast, hstep', hdist'⟩ :=
              ih ((m₁ - (i + 1)) + (m₂ - (j + 1))) (by omega) (i + 1) (j + 1) hi_lt hj_lt rfl
                heq_next
            rcases hstep₁ ⟨i, hi_lt⟩ with h1 | h2 | h3
            · exact absurd ⟨hi_lt, h1.2⟩ hcase1
            · rcases hstep₂ ⟨j, hj_lt⟩ with g1 | g2 | g3
              · refine ⟨m', a', b', ?_, ?_, halast, hblast, hstep', hdist'⟩
                · rw [ha0]; exact h2.1
                · rw [hb0]; exact g1.2
              · exact absurd ⟨hj_lt, g2.1⟩ hcase2
              · refine ⟨m' + 1, Fin.cons (a₁ ⟨i, Nat.lt_succ_of_le hi⟩) a',
                  Fin.cons (b₂ ⟨j, Nat.lt_succ_of_le hj⟩) b', rfl, rfl, halast, hblast,
                  fun s ↦ ?_, fun u ↦ Fin.cases hstep_dist hdist' u⟩
                refine Fin.cases ?_ (fun s' ↦ hstep' s') s
                right; left
                simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_one,
                  ha0, hb0]
                exact ⟨h2.1, g3.2⟩
            · rcases hstep₂ ⟨j, hj_lt⟩ with g1 | g2 | g3
              · refine ⟨m' + 1, Fin.cons (a₁ ⟨i, Nat.lt_succ_of_le hi⟩) a',
                  Fin.cons (b₂ ⟨j, Nat.lt_succ_of_le hj⟩) b', rfl, rfl, halast, hblast,
                  fun s ↦ ?_, fun u ↦ Fin.cases hstep_dist hdist' u⟩
                refine Fin.cases ?_ (fun s' ↦ hstep' s') s
                left
                simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_one,
                  ha0, hb0]
                exact ⟨h3.1, g1.2⟩
              · exact absurd ⟨hj_lt, g2.1⟩ hcase2
              · refine ⟨m' + 1, Fin.cons (a₁ ⟨i, Nat.lt_succ_of_le hi⟩) a',
                  Fin.cons (b₂ ⟨j, Nat.lt_succ_of_le hj⟩) b', rfl, rfl, halast, hblast,
                  fun s ↦ ?_, fun u ↦ Fin.cases hstep_dist hdist' u⟩
                refine Fin.cases ?_ (fun s' ↦ hstep' s') s
                right; right
                simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_one,
                  ha0, hb0]
                exact ⟨h3.1, g3.2⟩
  have heq0 : b₁ ⟨0, Nat.zero_lt_succ m₁⟩ = a₂ ⟨0, Nat.zero_lt_succ m₂⟩ := by
    change b₁ 0 = a₂ 0; rw [hb₁0, ha₂0]
  obtain ⟨m, a, b, ha0, hb0, halast, hblast, hstep, hdist⟩ :=
    hmain (m₁ + m₂) 0 0 (Nat.zero_le m₁) (Nat.zero_le m₂) (by omega) heq0
  refine ⟨m, a, b, ⟨by omega, ?_, ?_, halast, hblast, hstep⟩, hdist⟩
  · exact ha0.trans ha₁0
  · exact hb0.trans hb₂0

/-- Triangle inequality for the discrete Fréchet distance when $1 \le k$. -/
theorem discreteFrechetDist_triangle {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (hk : 1 ≤ k) (Ψ₁ Ψ₂ Ψ₃ : Fin k → E) :
    discreteFrechetDist Ψ₁ Ψ₃ ≤ discreteFrechetDist Ψ₁ Ψ₂ + discreteFrechetDist Ψ₂ Ψ₃ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r₁, ⟨m₁, a₁, b₁, hc₁, hr₁⟩, hr₁_lt⟩ :=
    exists_lt_of_csInf_lt (discreteFrechetDist_nonempty hk Ψ₁ Ψ₂)
      (by linarith : discreteFrechetDist Ψ₁ Ψ₂ < discreteFrechetDist Ψ₁ Ψ₂ + ε / 2)
  obtain ⟨r₂, ⟨m₂, a₂, b₂, hc₂, hr₂⟩, hr₂_lt⟩ :=
    exists_lt_of_csInf_lt (discreteFrechetDist_nonempty hk Ψ₂ Ψ₃)
      (by linarith : discreteFrechetDist Ψ₂ Ψ₃ < discreteFrechetDist Ψ₂ Ψ₃ + ε / 2)
  obtain ⟨m, a, b, hc, hr⟩ := merge_discrete_couplings hc₁ hc₂ hr₁ hr₂
  have hle : discreteFrechetDist Ψ₁ Ψ₃ ≤ r₁ + r₂ :=
    csInf_le (discreteFrechetDist_bddBelow Ψ₁ Ψ₃) ⟨m, a, b, hc, hr⟩
  linarith

/-- Predicate asserting that consecutive samples of a $k$-discrete trajectory are distinct
(no repeated consecutive states / stuttering). -/
def IsStutterFree {E : Type*} {k : ℕ} (Ψ : Fin k → E) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < k), Ψ ⟨i + 1, hi⟩ ≠ Ψ ⟨i, Nat.lt_of_succ_lt hi⟩

@[simp]
theorem isStutterFree_succ_iff {E : Type*} {n : ℕ} (Ψ : Fin (n + 1) → E) :
    IsStutterFree Ψ ↔ ∀ j : Fin n, Ψ j.succ ≠ Ψ j.castSucc :=
  ⟨fun h j ↦ h j.1 (Nat.succ_lt_succ j.2), fun h i hi ↦ h ⟨i, Nat.lt_of_succ_lt_succ hi⟩⟩

theorem isDiscreteCoupling_surj_left {k m : ℕ} {a b : Fin (m + 1) → Fin k}
    (hc : IsDiscreteCoupling k m a b) (x : Fin k) : ∃ u : Fin (m + 1), a u = x := by
  rcases hc with ⟨hk, ha0, _, halast, _, hstep⟩
  have hlast_val : (Fin.last m).1 = m := Fin.val_last m
  have halast_val : (a (Fin.last m)).1 = k - 1 := congrArg Fin.val halast
  have hreach : ∀ (n : ℕ) (hn : n < k), ∃ u : Fin (m + 1), (a u).1 = n := by
    intro n
    induction n with
    | zero => intro _; exact ⟨0, congrArg Fin.val ha0⟩
    | succ n ih =>
      intro hn
      obtain ⟨u, hu⟩ := ih (Nat.lt_of_succ_lt hn)
      have hnot_last : u.1 < m := by
        by_contra hge
        have hu_le : u.1 ≤ m := Nat.le_of_lt_succ u.2
        have hum : u = Fin.last m := Fin.ext (by omega)
        rw [hum, halast] at hu; omega
      let S := Finset.univ.filter fun s : Fin m ↦ u.1 ≤ s.1 ∧ (a s.succ).1 ≠ (a s.castSucc).1
      have hS_ne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hconst : ∀ (t : ℕ) (ht : u.1 + t ≤ m),
            (a ⟨u.1 + t, Nat.lt_succ_of_le ht⟩).1 = n := by
          intro t
          induction t with
          | zero => intro _; simpa using hu
          | succ t iht =>
            intro ht
            have hmem : (⟨u.1 + t, by omega⟩ : Fin m) ∉ S := by simp [hemp]
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hmem
            exact (hmem (Nat.le_add_right _ _)).trans (iht (by omega))
        have hlast_eq := hconst (m - u.1) (by omega)
        have hidx :
            (⟨u.1 + (m - u.1), Nat.lt_succ_of_le (by omega)⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (by simp; omega)
        rw [hidx, halast] at hlast_eq; omega
      let s₀ := S.min' hS_ne
      have hs₀_mem : s₀ ∈ S := Finset.min'_mem S hS_ne
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs₀_mem
      have hcast_eq : (a s₀.castSucc).1 = n := by
        have hconst : ∀ (t : ℕ) (ht : u.1 + t ≤ s₀.1),
            (a ⟨u.1 + t, by omega⟩).1 = n := by
          intro t
          induction t with
          | zero => intro _; simpa using hu
          | succ t iht =>
            intro ht
            have hnot_mem : (⟨u.1 + t, by omega⟩ : Fin m) ∉ S := by
              intro hmem
              have hle := Finset.min'_le S _ hmem
              change s₀.1 ≤ u.1 + t at hle; omega
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_mem
            push Not at hnot_mem
            exact (hnot_mem (Nat.le_add_right _ _)).trans (iht (by omega))
        have h1 := hconst (s₀.1 - u.1) (by omega)
        have hidx : (⟨u.1 + (s₀.1 - u.1), by omega⟩ : Fin (m + 1)) = s₀.castSucc := by
          ext; simp; omega
        rwa [hidx] at h1
      have ha_lt := (a s₀.succ).2
      refine ⟨s₀.succ, ?_⟩
      rcases hstep s₀ with h1 | h2 | h3
      · have := h1.1; omega
      · exact absurd (congrArg Fin.val h2.1) hs₀_mem.2
      · have := h3.1; omega
  obtain ⟨u, hu⟩ := hreach x.1 x.2
  exact ⟨u, Fin.ext hu⟩

theorem isDiscreteCoupling_surj_right {k m : ℕ} {a b : Fin (m + 1) → Fin k}
    (hc : IsDiscreteCoupling k m a b) (x : Fin k) : ∃ u : Fin (m + 1), b u = x := by
  rcases hc with ⟨hk, ha0, hb0, halast, hblast, hstep⟩
  refine isDiscreteCoupling_surj_left ⟨hk, hb0, ha0, hblast, halast, fun j ↦ ?_⟩ x
  rcases hstep j with h1 | h2 | h3
  · exact Or.inr (Or.inl ⟨h1.2, h1.1⟩)
  · exact Or.inl ⟨h2.2, h2.1⟩
  · exact Or.inr (Or.inr ⟨h3.2, h3.1⟩)

/-- The discrete Fréchet distance is a trajectory metric on stutter-free $k$-discrete
trajectories (`content.tex:293`, Eiter and Mannila 1994). -/
theorem isTrajectoryMetric_discreteFrechetDist_stutterFree {E : Type*} [MetricSpace E]
    {k : ℕ} (hk : 1 ≤ k) :
    IsTrajectoryMetric
      (fun Ψ₁ Ψ₂ : {Ψ : Fin k → E // IsStutterFree Ψ} ↦ discreteFrechetDist Ψ₁.1 Ψ₂.1) where
  eq_zero_iff Ψ₁ Ψ₂ := by
    refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ discreteFrechetDist_self hk Ψ₁.1⟩
    let S := Finset.image (fun p : Fin k × Fin k ↦ dist (Ψ₁.1 p.1) (Ψ₂.1 p.2)) Finset.univ
    let posS := S.filter (fun r ↦ 0 < r)
    have hzero_pair : ∃ (m : ℕ) (a b : Fin (m + 1) → Fin k),
        IsDiscreteCoupling k m a b ∧ ∀ u : Fin (m + 1), Ψ₁.1 (a u) = Ψ₂.1 (b u) := by
      by_cases hne : posS.Nonempty
      · let ε := posS.min' hne
        have hε_pos : 0 < ε := (Finset.mem_filter.mp (Finset.min'_mem posS hne)).2
        obtain ⟨r, ⟨m, a, b, hc, hr⟩, hr_lt⟩ :=
          exists_lt_of_csInf_lt (discreteFrechetDist_nonempty hk Ψ₁.1 Ψ₂.1)
            (by linarith : discreteFrechetDist Ψ₁.1 Ψ₂.1 < ε)
        refine ⟨m, a, b, hc, fun u ↦ ?_⟩
        rw [← dist_eq_zero]
        by_contra hne0
        have hpos : 0 < dist (Ψ₁.1 (a u)) (Ψ₂.1 (b u)) :=
          lt_of_le_of_ne dist_nonneg (Ne.symm hne0)
        have hmem_pos : dist (Ψ₁.1 (a u)) (Ψ₂.1 (b u)) ∈ posS := by
          simp only [posS, S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨(a u, b u), rfl⟩, hpos⟩
        linarith [Finset.min'_le posS _ hmem_pos, hr u]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨k - 1, Fin.cast (Nat.sub_add_cancel hk), Fin.cast (Nat.sub_add_cancel hk),
          isDiscreteCoupling_diag hk, fun u ↦ ?_⟩
        rw [← dist_eq_zero]
        by_contra hne0
        have hpos : 0 < dist (Ψ₁.1 (Fin.cast (Nat.sub_add_cancel hk) u))
            (Ψ₂.1 (Fin.cast (Nat.sub_add_cancel hk) u)) :=
          lt_of_le_of_ne dist_nonneg (Ne.symm hne0)
        have hmem_pos : dist (Ψ₁.1 (Fin.cast (Nat.sub_add_cancel hk) u))
            (Ψ₂.1 (Fin.cast (Nat.sub_add_cancel hk) u)) ∈ posS := by
          simp only [posS, S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨(_, _), rfl⟩, hpos⟩
        rw [hne] at hmem_pos
        exact Finset.notMem_empty _ hmem_pos
    obtain ⟨m, a, b, hc, heq_ab⟩ := hzero_pair
    rcases hc with ⟨hk0, ha0, hb0, halast, hblast, hstep⟩
    have hab_eq : ∀ u : Fin (m + 1), a u = b u := by
      intro u; rcases u with ⟨idx, hidx⟩
      induction idx with
      | zero => exact ha0.trans hb0.symm
      | succ idx ih =>
        have hprev := ih (Nat.lt_of_succ_lt hidx)
        let s : Fin m := ⟨idx, Nat.lt_of_succ_lt_succ hidx⟩
        rcases hstep s with h1 | h2 | h3
        · exfalso
          have hval1 : Ψ₁.1 (a s.succ) = Ψ₁.1 (a s.castSucc) := by
            rw [heq_ab s.succ, h1.2, ← heq_ab s.castSucc]
          have hidx_eq : a s.succ = ⟨(a s.castSucc).1 + 1, by omega⟩ := Fin.ext h1.1
          rw [hidx_eq] at hval1
          exact Ψ₁.2 (a s.castSucc).1 (by omega) hval1
        · exfalso
          have hval2 : Ψ₂.1 (b s.succ) = Ψ₂.1 (b s.castSucc) := by
            rw [← heq_ab s.succ, h2.1, heq_ab s.castSucc]
          have hidx_eq : b s.succ = ⟨(b s.castSucc).1 + 1, by omega⟩ := Fin.ext h2.2
          rw [hidx_eq] at hval2
          exact Ψ₂.2 (b s.castSucc).1 (by omega) hval2
        · ext
          have hpv : (a s.castSucc).1 = (b s.castSucc).1 := congrArg Fin.val hprev
          have h3a := h3.1; have h3b := h3.2
          change (a s.succ).1 = (b s.succ).1; omega
    ext i
    obtain ⟨u, hu⟩ := isDiscreteCoupling_surj_left ⟨hk0, ha0, hb0, halast, hblast, hstep⟩ i
    rw [← hu, heq_ab u, hab_eq u]
  symm Ψ₁ Ψ₂ := discreteFrechetDist_symm Ψ₁.1 Ψ₂.1
  triangle Ψ₁ Ψ₂ Ψ₃ := discreteFrechetDist_triangle hk Ψ₁.1 Ψ₂.1 Ψ₃.1

/-- Stutter-free discrete Fréchet metric on `Fin (n + 1)` with direct `j.succ` / `j.castSucc`
stutter-freedom condition. -/
theorem isTrajectoryMetric_discreteFrechetDist_stutterFree_succ {E : Type*} [MetricSpace E]
    (n : ℕ) :
    IsTrajectoryMetric
      (fun Ψ₁ Ψ₂ : {Ψ : Fin (n + 1) → E // ∀ j : Fin n, Ψ j.succ ≠ Ψ j.castSucc} ↦
        discreteFrechetDist Ψ₁.1 Ψ₂.1) := by
  let emb : {Ψ : Fin (n + 1) → E // ∀ j : Fin n, Ψ j.succ ≠ Ψ j.castSucc} →
      {Ψ : Fin (n + 1) → E // IsStutterFree Ψ} :=
    fun Ψ ↦ ⟨Ψ.1, (isStutterFree_succ_iff Ψ.1).mpr Ψ.2⟩
  have hm := isTrajectoryMetric_discreteFrechetDist_stutterFree (E := E) (Nat.le_add_left 1 n)
  exact
    { eq_zero_iff := fun Ψ₁ Ψ₂ ↦
        (hm.eq_zero_iff (emb Ψ₁) (emb Ψ₂)).trans
          ⟨fun h ↦ Subtype.ext
              (congrArg (Subtype.val : {Ψ : Fin (n + 1) → E // IsStutterFree Ψ} → _) h),
            fun h ↦ congrArg emb h⟩
      symm := fun Ψ₁ Ψ₂ ↦ hm.symm (emb Ψ₁) (emb Ψ₂)
      triangle := fun Ψ₁ Ψ₂ Ψ₃ ↦ hm.triangle (emb Ψ₁) (emb Ψ₂) (emb Ψ₃) }

/-- Explicit counterexample showing discrete Fréchet distance does not separate trajectories with
stuttering: for $k = 4$, $\Psi_1 = (0, 0, 1, 1)$ and $\Psi_2 = (0, 1, 1, 1)$ satisfy
$\Psi_1 \neq \Psi_2$ while $d_{F_\Delta}(\Psi_1, \Psi_2) = 0$. -/
theorem discreteFrechetDist_stutter_counterexample :
    ∃ Ψ₁ Ψ₂ : Fin 4 → ℝ, Ψ₁ ≠ Ψ₂ ∧ discreteFrechetDist Ψ₁ Ψ₂ = 0 := by
  let Ψ₁ : Fin 4 → ℝ := ![0, 0, 1, 1]
  let Ψ₂ : Fin 4 → ℝ := ![0, 1, 1, 1]
  refine ⟨Ψ₁, Ψ₂, fun h ↦ by have h1 := congrFun h 1; norm_num [Ψ₁, Ψ₂] at h1, ?_⟩
  refine le_antisymm ?_ (discreteFrechetDist_nonneg Ψ₁ Ψ₂)
  let a : Fin 5 → Fin 4 := ![0, 1, 2, 3, 3]
  let b : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]
  refine csInf_le (discreteFrechetDist_bddBelow Ψ₁ Ψ₂) ⟨4, a, b, ?_, fun u ↦ ?_⟩
  · refine ⟨by decide, rfl, rfl, rfl, rfl, fun j ↦ ?_⟩; fin_cases j <;> decide
  · fin_cases u <;> simp [Ψ₁, Ψ₂, a, b]

/-- Axis-only discrete coupling matching the literal formula in `content.tex:298` without the
diagonal advance step $(a_{j+1} = a_j + 1 \land b_{j+1} = b_j + 1)$. -/
def IsAxisOnlyDiscreteCoupling (k m : ℕ) (a b : Fin (m + 1) → Fin k) : Prop :=
  ∃ hk : 0 < k,
    a 0 = ⟨0, hk⟩ ∧ b 0 = ⟨0, hk⟩ ∧
    a (Fin.last m) = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ∧
    b (Fin.last m) = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ∧
    ∀ j : Fin m,
      ((a j.succ).1 = (a j.castSucc).1 + 1 ∧ b j.succ = b j.castSucc) ∨
      (a j.succ = a j.castSucc ∧ (b j.succ).1 = (b j.castSucc).1 + 1)

/-- Without diagonal coupling steps, every axis-only self-coupling of
$\Psi = (0, 1) \in \mathbb{R}^2$ has maximum distance $\ge 1$, so the axis-only discrete Fréchet
self-distance is nonzero. -/
theorem axisOnlyCoupling_self_ne_zero :
    let Ψ : Fin 2 → ℝ := ![0, 1]
    (∀ (m : ℕ) (a b : Fin (m + 1) → Fin 2),
      IsAxisOnlyDiscreteCoupling 2 m a b → ∃ u : Fin (m + 1), 1 ≤ dist (Ψ (a u)) (Ψ (b u))) ∧
      sInf {r : ℝ | ∃ (m : ℕ) (a b : Fin (m + 1) → Fin 2),
        IsAxisOnlyDiscreteCoupling 2 m a b ∧
        ∀ u : Fin (m + 1), dist (Ψ (a u)) (Ψ (b u)) ≤ r} ≠ 0 := by
  intro Ψ
  have hstep_ge : ∀ (m : ℕ) (a b : Fin (m + 1) → Fin 2),
      IsAxisOnlyDiscreteCoupling 2 m a b → ∃ u : Fin (m + 1), 1 ≤ dist (Ψ (a u)) (Ψ (b u)) := by
    intro m a b ⟨_, ha0, hb0, halast, hblast, hstep⟩
    have hsum : ∀ (t : ℕ) (ht : t < m + 1), (a ⟨t, ht⟩).1 + (b ⟨t, ht⟩).1 = t := by
      intro t
      induction t with
      | zero =>
        intro _
        have ha : (a 0).1 = 0 := congrArg Fin.val ha0
        have hb : (b 0).1 = 0 := congrArg Fin.val hb0
        change (a 0).1 + (b 0).1 = 0; omega
      | succ t ih =>
        intro ht
        have hprev := ih (Nat.lt_of_succ_lt ht)
        rcases hstep ⟨t, Nat.lt_of_succ_lt_succ ht⟩ with h1 | h2
        · have ha1 : (a ⟨t + 1, ht⟩).1 = (a ⟨t, Nat.lt_of_succ_lt ht⟩).1 + 1 := h1.1
          have hb1 : (b ⟨t + 1, ht⟩).1 = (b ⟨t, Nat.lt_of_succ_lt ht⟩).1 :=
            congrArg Fin.val h1.2
          omega
        · have ha2 : (a ⟨t + 1, ht⟩).1 = (a ⟨t, Nat.lt_of_succ_lt ht⟩).1 :=
            congrArg Fin.val h2.1
          have hb2 : (b ⟨t + 1, ht⟩).1 = (b ⟨t, Nat.lt_of_succ_lt ht⟩).1 + 1 := h2.2
          omega
    have hm_eq : m = 2 := by
      have hlast := hsum m (Nat.lt_succ_self m)
      have ha : (a (Fin.last m)).1 = 1 := congrArg Fin.val halast
      have hb : (b (Fin.last m)).1 = 1 := congrArg Fin.val hblast
      change (a (Fin.last m)).1 + (b (Fin.last m)).1 = m at hlast; omega
    have h1_lt : 1 < m + 1 := by omega
    refine ⟨⟨1, h1_lt⟩, ?_⟩
    have hsum1 := hsum 1 h1_lt
    have ha_lt := (a ⟨1, h1_lt⟩).2
    have hb_lt := (b ⟨1, h1_lt⟩).2
    by_cases ha1 : (a ⟨1, h1_lt⟩).1 = 1
    · have ha_eq : a ⟨1, h1_lt⟩ = 1 := Fin.ext ha1
      have hb_eq : b ⟨1, h1_lt⟩ = 0 := Fin.ext (by omega)
      simp [Ψ, ha_eq, hb_eq]
    · have ha_eq : a ⟨1, h1_lt⟩ = 0 := Fin.ext (by omega)
      have hb_eq : b ⟨1, h1_lt⟩ = 1 := Fin.ext (by omega)
      simp [Ψ, ha_eq, hb_eq]
  refine ⟨hstep_ge, ?_⟩
  have hne : {r : ℝ | ∃ (m : ℕ) (a b : Fin (m + 1) → Fin 2),
      IsAxisOnlyDiscreteCoupling 2 m a b ∧
      ∀ u : Fin (m + 1), dist (Ψ (a u)) (Ψ (b u)) ≤ r}.Nonempty := by
    let a : Fin 3 → Fin 2 := ![0, 1, 1]
    let b : Fin 3 → Fin 2 := ![0, 0, 1]
    refine ⟨1, 2, a, b, ⟨by decide, rfl, rfl, rfl, rfl, fun j ↦ ?_⟩, fun u ↦ ?_⟩
    · fin_cases j <;> decide
    · fin_cases u <;> simp [Ψ, a, b]
  have hge1 : 1 ≤ sInf {r : ℝ | ∃ (m : ℕ) (a b : Fin (m + 1) → Fin 2),
      IsAxisOnlyDiscreteCoupling 2 m a b ∧
      ∀ u : Fin (m + 1), dist (Ψ (a u)) (Ψ (b u)) ≤ r} :=
    le_csInf hne fun r ⟨m, a, b, hc, hr⟩ ↦ let ⟨u, hu⟩ := hstep_ge m a b hc; le_trans hu (hr u)
  linarith

end DiscreteFrechet

end Papers.arxiv_2401_09222
