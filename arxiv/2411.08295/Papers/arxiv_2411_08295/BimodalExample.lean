module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Max Hird, Youjia Wang,
   "Improving the Convergence of Markov Chains via Permutations and Projections",
   arXiv:2411.08295v3, https://arxiv.org/abs/2411.08295v3, DOI: https://doi.org/10.1002/rsa.70016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08295.Defs
public import Papers.arxiv_2411_08295.MetropolisMH

/-!
# Discrete Bimodal Metropolis–Hastings Example

Formalization of the discrete bimodal example in Section 7 (`sec:MH`) of Choi–Hird–Wang
(`arXiv:2411.08295`), proved under standard Lean axioms:
* the bimodal Hamiltonian $H$ and nearest-neighbor proposal on $\{-J, \ldots, J\}$ together with
  the valley-swapping involution $\psi$;
* the $J = 1$ edge case where $h(P_\beta) = 0$ (`bimodal_criticalHeight_one`);
* critical heights for all $J \ge 2$ (`bimodal_criticalHeight_eq` and
  `bimodal_projected_criticalHeight_eq_zero`);
* Proposition 7.2 (`bimodal_projected_relaxation_log_limit`, `bimodal_mh_relaxation_log_limit`) on
  subexponential versus exponential relaxation-time scaling as $\beta \to \infty$;
* Proposition 7.3 (`bimodal_projected_relaxation_le_four_mul_sq`,
  `bimodal_projected_relaxation_le_cubic`) establishing uniform-in-$\beta$ polynomial
  relaxation-time bounds $\mathcal{O}(J^2)$ and $\mathcal{O}(J^3)$.

## Source correspondence

`main_May2025_black.tex` (`arXiv:2411.08295`):
* Discrete bimodal example & Propositions 7.2–7.3 (lines 1208–1244):
  `bimodalCoord`, `bimodalH`, `bimodalProposal`, `bimodalSwap`, `bimodal_criticalHeight_one`,
  `bimodal_criticalHeight_eq`, `bimodal_projected_criticalHeight_eq_zero`,
  `bimodal_projected_relaxation_log_limit`, `bimodal_mh_relaxation_log_limit`,
  `bimodal_projected_relaxation_le_four_mul_sq`, `bimodal_projected_relaxation_le_cubic`.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2411_08295

section DiscreteBimodalExample

private lemma list_sum_map_le {α : Type*} {f g : α → ℝ} {l : List α}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))

private lemma mul_list_sum (c : ℝ) (l : List ℝ) : c * l.sum = (l.map (c * ·)).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [mul_add, ih]

/-- Integer coordinate $x(i) = i - J \in \{-J, \ldots, J\}$ for the discrete bimodal model. -/
def bimodalCoord (J : ℕ) (i : Fin (2 * J + 1)) : ℤ := (i : ℤ) - J

@[simp]
lemma bimodalCoord_apply (J : ℕ) (i : Fin (2 * J + 1)) : bimodalCoord J i = (i : ℤ) - J := by rfl

/-- Bimodal Hamiltonian on $\{-J, \ldots, J\}$: $H(x) = -|x|$ for $x < J - 1$, $H(J - 1) = -J$,
and $H(J) = -J - 1$. -/
def bimodalH (J : ℕ) (i : Fin (2 * J + 1)) : ℝ :=
  let x := bimodalCoord J i
  if x < (J : ℤ) - 1 then -((|x| : ℤ) : ℝ)
  else if x = (J : ℤ) - 1 then -(J : ℝ)
  else -(J : ℝ) - 1

lemma bimodalH_def (J : ℕ) : bimodalH J = fun i ↦
    let x := bimodalCoord J i
    if x < (J : ℤ) - 1 then -((|x| : ℤ) : ℝ)
    else if x = (J : ℤ) - 1 then -(J : ℝ)
    else -(J : ℝ) - 1 := by rfl

@[simp]
lemma bimodalH_apply (J : ℕ) (i : Fin (2 * J + 1)) : bimodalH J i =
    if bimodalCoord J i < (J : ℤ) - 1 then -((|bimodalCoord J i| : ℤ) : ℝ)
    else if bimodalCoord J i = (J : ℤ) - 1 then -(J : ℝ)
    else -(J : ℝ) - 1 := by rfl

/-- Nearest-neighbor random walk proposal on $\{-J, \ldots, J\}$ with holding probability $1/2$
at the boundaries $\pm J$. -/
noncomputable def bimodalProposal (J : ℕ) : Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ :=
  Matrix.of fun i j ↦
    if J = 0 then 1
    else if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 2 * J ∧ j.val = 2 * J) ∨
        i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 / 2 : ℝ)
    else 0

lemma bimodalProposal_def (J : ℕ) : bimodalProposal J = Matrix.of fun i j ↦
    if J = 0 then 1
    else if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 2 * J ∧ j.val = 2 * J) ∨
        i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 / 2 : ℝ)
    else 0 := by rfl

@[simp]
lemma bimodalProposal_apply (J : ℕ) (i j : Fin (2 * J + 1)) : bimodalProposal J i j =
    if J = 0 then 1
    else if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 2 * J ∧ j.val = 2 * J) ∨
        i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 / 2 : ℝ)
    else 0 := by rfl

/-- The involution $\psi$ swapping $-J$ (index $0$) and $J - 1$ (index $2J - 1$) while fixing
all other states. -/
def bimodalSwap (J : ℕ) : Equiv.Perm (Fin (2 * J + 1)) :=
  Equiv.swap ⟨0, by omega⟩ ⟨2 * J - 1, by omega⟩

lemma bimodalSwap_def (J : ℕ) :
    bimodalSwap J = Equiv.swap (⟨0, by omega⟩ : Fin (2 * J + 1)) ⟨2 * J - 1, by omega⟩ := by rfl

lemma bimodalSwap_involutive (J : ℕ) (i : Fin (2 * J + 1)) :
    bimodalSwap J (bimodalSwap J i) = i := Equiv.swap_apply_self _ _ i

private lemma bimodalH_le_zero (J : ℕ) (i : Fin (2 * J + 1)) : bimodalH J i ≤ 0 := by
  rw [bimodalH_apply]; split_ifs
  · have : (0 : ℝ) ≤ (|bimodalCoord J i| : ℤ) := by exact_mod_cast abs_nonneg (bimodalCoord J i)
    linarith
  · linarith [Nat.cast_nonneg (α := ℝ) J]
  · linarith [Nat.cast_nonneg (α := ℝ) J]

private lemma bimodalH_ge_min (J : ℕ) (i : Fin (2 * J + 1)) : -(J : ℝ) - 1 ≤ bimodalH J i := by
  rw [bimodalH_apply]; split_ifs
  · have h1 : |bimodalCoord J i| ≤ (J : ℤ) := by rw [bimodalCoord_apply, abs_le]; omega
    have h2 : ((|bimodalCoord J i| : ℤ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast h1
    linarith
  · linarith
  · linarith

private lemma bimodalH_last (J : ℕ) : bimodalH J ⟨2 * J, by omega⟩ = -(J : ℝ) - 1 := by
  rw [bimodalH_apply, bimodalCoord_apply]; dsimp; split_ifs <;> first | rfl | omega

private lemma bimodalH_zero {J : ℕ} (hJ : 1 ≤ J) : bimodalH J ⟨0, by omega⟩ = -(J : ℝ) := by
  rw [bimodalH_apply, bimodalCoord_apply]; dsimp; split_ifs with h1 h2
  · rw [show |(0 : ℤ) - (J : ℤ)| = (J : ℤ) by simp]; simp
  · rfl
  · omega

private lemma bimodalH_penult {J : ℕ} (hJ : 1 ≤ J) :
    bimodalH J ⟨2 * J - 1, by omega⟩ = -(J : ℝ) := by
  rw [bimodalH_apply, bimodalCoord_apply]; dsimp; split_ifs <;> try omega
  rfl

private lemma bimodalH_mid {J : ℕ} (hJ : 2 ≤ J) : bimodalH J ⟨J, by omega⟩ = 0 := by
  rw [bimodalH_apply, bimodalCoord_apply]; dsimp; split_ifs with h1 <;> simp at h1 ⊢ <;> omega

private lemma bimodalH_inf' (J : ℕ) :
    Finset.univ.inf' Finset.univ_nonempty (bimodalH J) = -(J : ℝ) - 1 :=
  le_antisymm
    ((Finset.inf'_le (f := bimodalH J) (Finset.mem_univ ⟨2 * J, by omega⟩)).trans_eq
      (bimodalH_last J))
    (Finset.le_inf' _ _ fun i _ ↦ bimodalH_ge_min J i)

private lemma bimodalH_left_val {J : ℕ} {i : Fin (2 * J + 1)} (hi : i.val ≤ J) (hJ : 2 ≤ J) :
    bimodalH J i = (i.val : ℝ) - (J : ℝ) := by
  rw [bimodalH_apply, bimodalCoord_apply]
  have hlt : (i.val : ℤ) - (J : ℤ) < (J : ℤ) - 1 := by omega
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, abs_of_nonpos (by omega)]
  push_cast; ring

private lemma bimodalH_right_strictAnti {J : ℕ} {i j : Fin (2 * J + 1)}
    (hi : J ≤ i.val) (hij : i.val < j.val) : bimodalH J j < bimodalH J i := by
  have hi_nn : (0 : ℤ) ≤ (i.val : ℤ) - (J : ℤ) := by omega
  have hj_nn : (0 : ℤ) ≤ (j.val : ℤ) - (J : ℤ) := by omega
  rw [bimodalH_apply, bimodalH_apply, bimodalCoord_apply, bimodalCoord_apply]
  split_ifs
  · rw [abs_of_nonneg hj_nn, abs_of_nonneg hi_nn]
    have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    push_cast; linarith
  · omega
  · omega
  · rw [abs_of_nonneg hi_nn]
    rename_i hlt_i
    have hlt : ((i.val : ℤ) - (J : ℤ) : ℝ) < (J : ℝ) - 1 := by exact_mod_cast hlt_i
    push_cast at hlt ⊢; linarith
  · omega
  · omega
  · rw [abs_of_nonneg hi_nn]
    rename_i hlt_i
    have hlt : ((i.val : ℤ) - (J : ℤ) : ℝ) < (J : ℝ) - 1 := by exact_mod_cast hlt_i
    push_cast at hlt ⊢; linarith
  · linarith
  · omega

/-- The swap involution $\psi$ preserves the bimodal Hamiltonian $H$ for all $J \ge 1$. -/
theorem bimodalH_bimodalSwap {J : ℕ} (hJ : 1 ≤ J) (i : Fin (2 * J + 1)) :
    bimodalH J (bimodalSwap J i) = bimodalH J i := by
  rw [bimodalSwap_def]
  by_cases h0 : i = ⟨0, by omega⟩
  · subst h0; rw [Equiv.swap_apply_left, bimodalH_penult hJ, bimodalH_zero hJ]
  · by_cases h1 : i = ⟨2 * J - 1, by omega⟩
    · subst h1; rw [Equiv.swap_apply_right, bimodalH_zero hJ, bimodalH_penult hJ]
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]

/-- For $J \ge 1$, `bimodalSwap J` is an equi-probability involution for the bimodal Gibbs
distribution at every inverse temperature $\beta$. -/
theorem isEquiProbInvolution_bimodalSwap {J : ℕ} (hJ : 1 ≤ J) (β : ℝ) :
    IsEquiProbInvolution (gibbsDist (bimodalH J) β) (bimodalSwap J) :=
  isEquiProbInvolution_gibbsDist_of_eq (bimodalSwap_involutive J) (bimodalH_bimodalSwap hJ) β

private lemma bimodalProposal_eq_half {J : ℕ} (hJ : 1 ≤ J) {i j : Fin (2 * J + 1)}
    (hc : (i.val = 0 ∧ j.val = 0) ∨ (i.val = 2 * J ∧ j.val = 2 * J) ∨
      i.val + 1 = j.val ∨ j.val + 1 = i.val) : bimodalProposal J i j = 1 / 2 := by
  rw [bimodalProposal_apply]; split_ifs <;> first | rfl | omega

private lemma bimodalProposal_eq_zero {J : ℕ} (hJ : 1 ≤ J) {i j : Fin (2 * J + 1)}
    (hc : ¬ ((i.val = 0 ∧ j.val = 0) ∨ (i.val = 2 * J ∧ j.val = 2 * J) ∨
      i.val + 1 = j.val ∨ j.val + 1 = i.val)) : bimodalProposal J i j = 0 := by
  rw [bimodalProposal_apply]; split_ifs <;> first | rfl | omega

private lemma sum_eq_one_of_two_halves {J : ℕ} {i a b : Fin (2 * J + 1)}
    (hab : a ≠ b) (ha : bimodalProposal J i a = 1 / 2) (hb : bimodalProposal J i b = 1 / 2)
    (hother : ∀ j : Fin (2 * J + 1), j ≠ a → j ≠ b → bimodalProposal J i j = 0) :
    ∑ j : Fin (2 * J + 1), bimodalProposal J i j = 1 := by
  rw [← Finset.sum_subset (s₁ := ({a, b} : Finset (Fin (2 * J + 1)))) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hab, ha, hb]; norm_num
  · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hother j hj.1 hj.2

/-- The bimodal nearest-neighbor proposal matrix is row-stochastic. -/
theorem isStochasticMatrix_bimodalProposal (J : ℕ) : IsStochasticMatrix (bimodalProposal J) := by
  refine ⟨fun i j ↦ by rw [bimodalProposal_apply]; split_ifs <;> norm_num, fun i ↦ ?_⟩
  by_cases hJ0 : J = 0
  · subst hJ0; simp [bimodalProposal_apply]
  · have hJ1 : 1 ≤ J := Nat.pos_of_ne_zero hJ0
    by_cases hi0 : i.val = 0
    · exact sum_eq_one_of_two_halves (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
        (by intro h; simp [Fin.ext_iff] at h)
        (bimodalProposal_eq_half hJ1 (by dsimp; omega))
        (bimodalProposal_eq_half hJ1 (by dsimp; omega))
        (fun j h1 h2 ↦ bimodalProposal_eq_zero hJ1 (by
          have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2; dsimp at *; omega))
    · by_cases hiE : i.val = 2 * J
      · exact sum_eq_one_of_two_halves (a := ⟨2 * J - 1, by omega⟩) (b := ⟨2 * J, by omega⟩)
          (by intro h; simp [Fin.ext_iff] at h; omega)
          (bimodalProposal_eq_half hJ1 (by dsimp; omega))
          (bimodalProposal_eq_half hJ1 (by dsimp; omega))
          (fun j h1 h2 ↦ bimodalProposal_eq_zero hJ1 (by
            have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2; dsimp at *; omega))
      · exact sum_eq_one_of_two_halves (a := ⟨i.val - 1, by omega⟩) (b := ⟨i.val + 1, by omega⟩)
          (by intro h; simp [Fin.ext_iff] at h)
          (bimodalProposal_eq_half hJ1 (by dsimp; omega))
          (bimodalProposal_eq_half hJ1 (by dsimp; omega))
          (fun j h1 h2 ↦ bimodalProposal_eq_zero hJ1 (by
            have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2; dsimp at *; omega))

/-- The bimodal nearest-neighbor proposal matrix is symmetric. -/
theorem isSymm_bimodalProposal (J : ℕ) : (bimodalProposal J).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, bimodalProposal_apply]
  split_ifs <;> first | rfl | omega

private def upWalk (J : ℕ) : (a d : ℕ) → (a + d < 2 * J + 1) → List (Fin (2 * J + 1))
  | a, 0, h => [⟨a, h⟩]
  | a, d + 1, h => ⟨a, by omega⟩ :: upWalk J (a + 1) d (by omega)

private lemma upWalk_head? (J a d : ℕ) (h : a + d < 2 * J + 1) :
    (upWalk J a d h).head? = some ⟨a, by omega⟩ := by cases d <;> rfl

private lemma upWalk_getLast? (J a d : ℕ) (h : a + d < 2 * J + 1) :
    (upWalk J a d h).getLast? = some ⟨a + d, h⟩ := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    have hne : upWalk J (a + 1) d (by omega) ≠ [] := by cases d <;> simp [upWalk]
    simp only [upWalk, List.getLast?_cons_of_ne_nil hne]
    rw [ih (a + 1) (by omega)]; congr 2; omega

private lemma upWalk_length (J a d : ℕ) (h : a + d < 2 * J + 1) :
    (upWalk J a d h).length = d + 1 := by
  induction d generalizing a with | zero => rfl | succ _ ih => simp [upWalk, ih]

private lemma upWalk_mem_bounds (J a d : ℕ) (h : a + d < 2 * J + 1)
    {z : Fin (2 * J + 1)} (hz : z ∈ upWalk J a d h) : a ≤ z.val ∧ z.val ≤ a + d := by
  induction d generalizing a with
  | zero => simp only [upWalk, List.mem_singleton] at hz; subst hz; dsimp; omega
  | succ d ih =>
    rcases List.mem_cons.mp hz with rfl | hm
    · dsimp; omega
    · obtain ⟨h1, h2⟩ := ih (a + 1) (by omega) hm; omega

private lemma upWalk_nodup (J a d : ℕ) (h : a + d < 2 * J + 1) : (upWalk J a d h).Nodup := by
  induction d generalizing a with
  | zero => exact List.nodup_singleton _
  | succ d ih =>
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, ih (a + 1) (by omega)⟩
    have := (upWalk_mem_bounds J (a + 1) d (by omega) hm).1; dsimp at this; omega

private lemma upWalk_edges (J a d : ℕ) (h : a + d < 2 * J + 1)
    {e : Fin (2 * J + 1) × Fin (2 * J + 1)} (he : e ∈ pathEdges (upWalk J a d h)) :
    e.2.val = e.1.val + 1 ∧ a ≤ e.1.val ∧ e.1.val + 1 ≤ a + d := by
  induction d generalizing a with
  | zero => simp only [upWalk, pathEdges_singleton, List.not_mem_nil] at he
  | succ d ih =>
    cases d with
    | zero =>
      simp only [upWalk, pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he
      subst he; dsimp; omega
    | succ d' =>
      change e ∈ pathEdges (⟨a, by omega⟩ :: ⟨a + 1, by omega⟩ ::
        upWalk J (a + 2) d' (by omega)) at he
      rw [pathEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | hm
      · dsimp; omega
      · obtain ⟨h1, h2, h3⟩ := ih (a + 1) (by omega) hm; omega

private lemma isProposalPath_upWalk {J : ℕ} (hJ : 1 ≤ J) (a d : ℕ) (h : a + d < 2 * J + 1) :
    IsProposalPath (bimodalProposal J) (upWalk J a d h) := by
  induction d generalizing a with
  | zero => exact (isProposalPath_iff _ _).mpr ⟨List.cons_ne_nil _ _, List.isChain_singleton _⟩
  | succ d ih =>
    have hrec := (isProposalPath_iff _ _).mp (ih (a + 1) (by omega))
    refine (isProposalPath_iff _ _).mpr ⟨List.cons_ne_nil _ _, ?_⟩
    cases d with
    | zero =>
      refine List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩
      rw [bimodalProposal_eq_half hJ (by dsimp; omega)]; norm_num
    | succ _ =>
      refine List.isChain_cons_cons.mpr ⟨?_, hrec.2⟩
      rw [bimodalProposal_eq_half hJ (by dsimp; omega)]; norm_num

private lemma isProposalPath_reverse_of_isSymm {S : Type*} {N : Matrix S S ℝ} (hN : N.IsSymm)
    {γ : List S} (hγ : IsProposalPath N γ) : IsProposalPath N γ.reverse := by
  rw [isProposalPath_iff] at hγ ⊢
  refine ⟨by simpa using hγ.1, ?_⟩
  rw [List.isChain_reverse]
  exact hγ.2.imp fun {u v} huv ↦ by
    have heq : N v u = N u v := by simpa [Matrix.transpose_apply] using congrFun (congrFun hN u) v
    linarith

private lemma quiverPath_of_isProposalPath {S : Type*} {N : Matrix S S ℝ} {γ : List S} {x y : S}
    (hγ : IsProposalPath N γ) (hh : γ.head? = some x) (hl : γ.getLast? = some y) :
    let _ : Quiver S := Matrix.toQuiver N
    ∃ p : Quiver.Path x y, p.length + 1 = γ.length := by
  let _ : Quiver S := Matrix.toQuiver N
  induction γ generalizing x with
  | nil => exact absurd rfl ((isProposalPath_iff _ _).mp hγ).1
  | cons a l ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
      exact ⟨Quiver.Path.nil, rfl⟩
    | cons b bs =>
      obtain ⟨hab, htl⟩ := List.isChain_cons_cons.mp ((isProposalPath_iff _ _).mp hγ).2
      obtain ⟨p, hp⟩ :=
        ih ((isProposalPath_iff _ _).mpr ⟨List.cons_ne_nil _ _, htl⟩) rfl (by simpa using hl)
      have he : a ⟶ b := PLift.up hab
      refine ⟨(Quiver.Path.nil.cons he).comp p, ?_⟩
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_nil,
        List.length_cons] at hp ⊢
      omega

/-- The bimodal nearest-neighbor proposal matrix is irreducible for every $J \in \mathbb{N}$. -/
theorem isIrreducible_bimodalProposal (J : ℕ) : (bimodalProposal J).IsIrreducible := by
  let _ : Quiver (Fin (2 * J + 1)) := Matrix.toQuiver (bimodalProposal J)
  refine ⟨(isStochasticMatrix_bimodalProposal J).nonneg, fun i j ↦ ?_⟩
  by_cases hJ0 : J = 0
  · subst hJ0
    have hij : i = j := Fin.ext (by omega); subst hij
    have he : 0 < bimodalProposal 0 i i := by rw [bimodalProposal_apply]; norm_num
    exact ⟨Quiver.Path.nil.cons (PLift.up he), by simp⟩
  · have hJ1 : 1 ≤ J := Nat.pos_of_ne_zero hJ0
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i.val = 0
      · have he : 0 < bimodalProposal J i i := by
          rw [bimodalProposal_eq_half hJ1 (by omega)]; norm_num
        exact ⟨Quiver.Path.nil.cons (PLift.up he), by simp⟩
      · set k : Fin (2 * J + 1) := ⟨i.val - 1, by omega⟩
        have h1 : 0 < bimodalProposal J i k := by
          rw [bimodalProposal_eq_half hJ1 (by dsimp [k]; omega)]; norm_num
        have h2 : 0 < bimodalProposal J k i := by
          rw [bimodalProposal_eq_half hJ1 (by dsimp [k]; omega)]; norm_num
        exact ⟨(Quiver.Path.nil.cons (PLift.up h1)).cons (PLift.up h2), by simp⟩
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hγ := isProposalPath_upWalk hJ1 i.val (j.val - i.val) (by omega)
        have hl : (upWalk J i.val (j.val - i.val) (by omega)).getLast? = some j := by
          rw [upWalk_getLast?]; exact congrArg some (Fin.ext (by dsimp; omega))
        obtain ⟨p, hp⟩ := quiverPath_of_isProposalPath hγ (by rw [upWalk_head?]) hl
        rw [upWalk_length] at hp; exact ⟨p, by omega⟩
      · have hγ := isProposalPath_reverse_of_isSymm (isSymm_bimodalProposal J)
          (isProposalPath_upWalk hJ1 j.val (i.val - j.val) (by omega))
        have hh : (upWalk J j.val (i.val - j.val) (by omega)).reverse.head? = some i := by
          rw [List.head?_reverse, upWalk_getLast?]; exact congrArg some (Fin.ext (by dsimp; omega))
        obtain ⟨p, hp⟩ := quiverPath_of_isProposalPath hγ hh
          (by rw [List.getLast?_reverse, upWalk_head?])
        rw [List.length_reverse, upWalk_length] at hp; exact ⟨p, by omega⟩

private lemma bimodalProposal_mono_minimaxElev {J : ℕ} (hJ : 1 ≤ J) {x y : Fin (2 * J + 1)}
    (hmono : ∀ z : Fin (2 * J + 1), min x.val y.val ≤ z.val → z.val ≤ max x.val y.val →
      bimodalH J z ≤ max (bimodalH J x) (bimodalH J y)) :
    minimaxElev (bimodalProposal J) (bimodalH J) x y ≤ max (bimodalH J x) (bimodalH J y) := by
  rcases le_total x.val y.val with hxy | hyx
  · have hγ := isProposalPath_upWalk hJ x.val (y.val - x.val) (by omega)
    have hl : (upWalk J x.val (y.val - x.val) (by omega)).getLast? = some y := by
      rw [upWalk_getLast?]; exact congrArg some (Fin.ext (by dsimp; omega))
    refine (minimaxElev_le_pathElev hγ (by rw [upWalk_head?]) hl).trans ?_
    rw [pathElev_le_iff ((isProposalPath_iff _ _).mp hγ).1]; intro z hz
    have hb := upWalk_mem_bounds J x.val _ _ hz
    exact hmono z (by omega) (by omega)
  · have hγ := isProposalPath_reverse_of_isSymm (isSymm_bimodalProposal J)
      (isProposalPath_upWalk hJ y.val (x.val - y.val) (by omega))
    have hh : (upWalk J y.val (x.val - y.val) (by omega)).reverse.head? = some x := by
      rw [List.head?_reverse, upWalk_getLast?]; exact congrArg some (Fin.ext (by dsimp; omega))
    refine (minimaxElev_le_pathElev hγ hh (by rw [List.getLast?_reverse, upWalk_head?])).trans ?_
    rw [pathElev_le_iff ((isProposalPath_iff _ _).mp hγ).1]; intro z hz
    have hb := upWalk_mem_bounds J y.val _ _ (List.mem_reverse.mp hz)
    exact hmono z (by omega) (by omega)

/-- Edge-case check ($J = 1$): when $J = 1$, $H = (-1, -1, -2)$ is monotone nonincreasing and
has critical height $h(P_\beta) = 0 \ne 1$, so the identity $h(P_\beta) = J$ requires $J \ge 2$. -/
theorem bimodal_criticalHeight_one : criticalHeight (bimodalProposal 1) (bimodalH 1) = 0 := by
  apply le_antisymm _ (criticalHeight_nonneg _ _)
  rw [criticalHeight_def, bimodalH_inf' 1]
  have hanti : ∀ a b : Fin 3, a.val ≤ b.val → bimodalH 1 b ≤ bimodalH 1 a := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [bimodalH_apply, bimodalCoord_apply]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 3 × Fin 3 ↦
      minimaxElev (bimodalProposal 1) (bimodalH 1) p.1 p.2 - bimodalH 1 p.1 - bimodalH 1 p.2) ≤
      (1 : ℝ) + 1 := by
    refine Finset.sup'_le _ _ fun ⟨x, y⟩ _ ↦ ?_
    have hme : minimaxElev (bimodalProposal 1) (bimodalH 1) x y ≤
        max (bimodalH 1 x) (bimodalH 1 y) :=
      bimodalProposal_mono_minimaxElev le_rfl fun z h1 _ ↦ by
        rcases le_total x.val y.val with h | h
        · exact (hanti x z (by omega)).trans (le_max_left _ _)
        · exact (hanti y z (by omega)).trans (le_max_right _ _)
    have h2 : -(1 : ℝ) - 1 ≤ bimodalH 1 x := by simpa using bimodalH_ge_min 1 x
    have h3 : -(1 : ℝ) - 1 ≤ bimodalH 1 y := by simpa using bimodalH_ge_min 1 y
    rcases le_total (bimodalH 1 x) (bimodalH 1 y) with h | h
    · rw [max_eq_right h] at hme; linarith
    · rw [max_eq_left h] at hme; linarith
  have h1 : -((1 : ℕ) : ℝ) - 1 = -2 := by norm_num
  linarith

private lemma mem_mid_of_bimodalProposal_path {J : ℕ} (hJ : 1 ≤ J)
    {γ : List (Fin (2 * J + 1))} (hγ : IsProposalPath (bimodalProposal J) γ)
    {a b : Fin (2 * J + 1)} (hh : γ.head? = some a) (hl : γ.getLast? = some b)
    (ha : a.val ≤ J) (hb : J ≤ b.val) : ⟨J, by omega⟩ ∈ γ := by
  induction γ generalizing a with
  | nil => exact absurd rfl ((isProposalPath_iff _ _).mp hγ).1
  | cons u l ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    by_cases hu : u.val = J
    · exact (Fin.ext hu : u = ⟨J, by omega⟩) ▸ List.mem_cons_self
    · cases l with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; omega
      | cons v vs =>
        obtain ⟨huv, htl⟩ := List.isChain_cons_cons.mp ((isProposalPath_iff _ _).mp hγ).2
        have hstep : v.val ≤ u.val + 1 := by
          rw [bimodalProposal_apply] at huv; split_ifs at huv <;> first | omega | linarith
        exact List.mem_cons_of_mem u
          (ih ((isProposalPath_iff _ _).mpr ⟨List.cons_ne_nil _ _, htl⟩) rfl
            (by simpa using hl) (by omega))

/-- For all $J \ge 2$, the critical height of the original bimodal Metropolis–Hastings chain
equals $J = H(0) - H(-J)$. -/
theorem bimodal_criticalHeight_eq {J : ℕ} (hJ : 2 ≤ J) :
    criticalHeight (bimodalProposal J) (bimodalH J) = (J : ℝ) := by
  have hJ1 : 1 ≤ J := by omega
  apply le_antisymm
  · rw [criticalHeight_def, bimodalH_inf' J]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin (2 * J + 1) × Fin (2 * J + 1) ↦
          minimaxElev (bimodalProposal J) (bimodalH J) p.1 p.2 - bimodalH J p.1 - bimodalH J p.2) ≤
        2 * (J : ℝ) + 1 := by
      refine Finset.sup'_le _ _ fun ⟨x, y⟩ _ ↦ ?_
      have hge_x := bimodalH_ge_min J x; have hge_y := bimodalH_ge_min J y
      by_cases hle : x.val ≤ J ∧ y.val ≤ J
      · have hme := bimodalProposal_mono_minimaxElev hJ1 (x := x) (y := y) fun z _ h2 ↦ by
          rw [bimodalH_left_val (by omega) hJ, bimodalH_left_val hle.1 hJ,
            bimodalH_left_val hle.2 hJ]
          rcases le_total x.val y.val with h | h
          · have : (z.val : ℝ) ≤ (y.val : ℝ) := by exact_mod_cast (show z.val ≤ y.val by omega)
            exact le_trans (by linarith) (le_max_right _ _)
          · have : (z.val : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast (show z.val ≤ x.val by omega)
            exact le_trans (by linarith) (le_max_left _ _)
        rcases le_total (bimodalH J x) (bimodalH J y) with h | h
        · rw [max_eq_right h] at hme; linarith
        · rw [max_eq_left h] at hme; linarith
      · by_cases hge : J ≤ x.val ∧ J ≤ y.val
        · have hme := bimodalProposal_mono_minimaxElev hJ1 (x := x) (y := y) fun z h1 _ ↦ by
            rcases le_total x.val y.val with h | h
            · rcases eq_or_lt_of_le (show x.val ≤ z.val by omega) with heq | hlt
              · rw [show z = x from Fin.ext heq.symm]; exact le_max_left _ _
              · exact (bimodalH_right_strictAnti hge.1 hlt).le.trans (le_max_left _ _)
            · rcases eq_or_lt_of_le (show y.val ≤ z.val by omega) with heq | hlt
              · rw [show z = y from Fin.ext heq.symm]; exact le_max_right _ _
              · exact (bimodalH_right_strictAnti hge.2 hlt).le.trans (le_max_right _ _)
          rcases le_total (bimodalH J x) (bimodalH J y) with h | h
          · rw [max_eq_right h] at hme; linarith
          · rw [max_eq_left h] at hme; linarith
        · have hme0 : minimaxElev (bimodalProposal J) (bimodalH J) x y ≤ 0 := by
            obtain ⟨γ, _, hγ, _, _, heq⟩ :=
              exists_nodup_proposalPath_eq_minimaxElev (isIrreducible_bimodalProposal J)
                (bimodalH J) x y
            rw [← heq, pathElev_le_iff ((isProposalPath_iff _ _).mp hγ).1]
            exact fun z _ ↦ bimodalH_le_zero J z
          rcases (show x.val ≤ J ∨ y.val ≤ J by omega) with hx | hy
          · linarith [bimodalH_left_val hx hJ, Nat.cast_nonneg (α := ℝ) x.val]
          · linarith [bimodalH_left_val hy hJ, Nat.cast_nonneg (α := ℝ) y.val]
    linarith
  · rw [criticalHeight_def, bimodalH_inf' J]
    have hme_lb : 0 ≤ minimaxElev (bimodalProposal J) (bimodalH J)
        ⟨0, by omega⟩ ⟨2 * J, by omega⟩ :=
      le_minimaxElev_of_forall (isIrreducible_bimodalProposal J) fun γ hγ hh hl ↦
        (bimodalH_mid hJ).symm.le.trans
          (le_pathElev_of_mem (mem_mid_of_bimodalProposal_path hJ1 hγ hh hl
            (by dsimp; omega) (by dsimp; omega)))
    have hle := Finset.le_sup' (f := fun p : Fin (2 * J + 1) × Fin (2 * J + 1) ↦
        minimaxElev (bimodalProposal J) (bimodalH J) p.1 p.2 - bimodalH J p.1 - bimodalH J p.2)
      (Finset.mem_univ (⟨0, by omega⟩, ⟨2 * J, by omega⟩))
    rw [bimodalH_zero hJ1, bimodalH_last J] at hle; linarith

/-- Downhill walk `[a, a-1, ..., 0, 2*J]` from the left valley to the global minimum `2*J`. -/
private def leftDownWalk (J : ℕ) : (a : ℕ) → (a < 2 * J + 1) → List (Fin (2 * J + 1))
  | 0, _ => [⟨0, by omega⟩, ⟨2 * J, by omega⟩]
  | k + 1, h => ⟨k + 1, h⟩ :: leftDownWalk J k (by omega)

private lemma leftDownWalk_props {J : ℕ} (hJ : 2 ≤ J) (a : ℕ) (ha : a < J) :
    let N' := piQMix (1 / 2 : ℝ) ((bimodalSwap J).permMatrix ℝ) (bimodalProposal J)
    let γ := leftDownWalk J a (by omega)
    IsProposalPath N' γ ∧ γ.head? = some ⟨a, by omega⟩ ∧ γ.getLast? = some ⟨2 * J, by omega⟩ ∧
      pathElev (bimodalH J) γ = bimodalH J ⟨a, by omega⟩ ∧ γ.Nodup ∧ (pathEdges γ).length ≤ J ∧
      ∀ e ∈ pathEdges γ, bimodalH J e.2 < bimodalH J e.1 ∧
        bimodalH J e.1 ≤ bimodalH J ⟨a, by omega⟩ ∧ (1 / 4 : ℝ) ≤ N' e.1 e.2 ∧ e.1.val < J := by
  have hJ1 : 1 ≤ J := by omega
  set N := bimodalProposal J; set Q := (bimodalSwap J).permMatrix ℝ
  set N' := piQMix (1 / 2 : ℝ) Q N
  have hN'_ge : ∀ u v, (1 / 2 : ℝ) * N u v ≤ N' u v := fun u v ↦ by
    rw [show N' u v = (1 / 2 : ℝ) * N u v + (1 - 1 / 2) * N (bimodalSwap J u) (bimodalSwap J v) by
      simp [N', Q, piQMix_apply, permMatrix_mul_mul_permMatrix_apply (bimodalSwap_involutive J)]]
    linarith [mul_nonneg (show (0 : ℝ) ≤ 1 - 1 / 2 by norm_num)
      ((isStochasticMatrix_bimodalProposal J).nonneg (bimodalSwap J u) (bimodalSwap J v))]
  have hjump : (1 / 4 : ℝ) ≤ N' ⟨0, by omega⟩ ⟨2 * J, by omega⟩ := by
    have hsw0 : bimodalSwap J ⟨0, by omega⟩ = ⟨2 * J - 1, by omega⟩ := Equiv.swap_apply_left _ _
    have hswg : bimodalSwap J ⟨2 * J, by omega⟩ = ⟨2 * J, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by intro h; simp [Fin.ext_iff] at h; omega)
        (by intro h; simp [Fin.ext_iff] at h; omega)
    have hhalf : N ⟨2 * J - 1, by omega⟩ ⟨2 * J, by omega⟩ = 1 / 2 :=
      bimodalProposal_eq_half hJ1 (by dsimp; omega)
    rw [show N' ⟨0, by omega⟩ ⟨2 * J, by omega⟩ = (1 / 2 : ℝ) * N ⟨0, by omega⟩ ⟨2 * J, by omega⟩ +
        (1 - 1 / 2) * N (bimodalSwap J ⟨0, by omega⟩) (bimodalSwap J ⟨2 * J, by omega⟩) by
      simp [N', Q, piQMix_apply, permMatrix_mul_mul_permMatrix_apply (bimodalSwap_involutive J)],
      hsw0, hswg, hhalf]
    linarith [(isStochasticMatrix_bimodalProposal J).nonneg ⟨0, by omega⟩ ⟨2 * J, by omega⟩]
  have hmem : ∀ k (hk : k < J) (u : Fin (2 * J + 1)), u ∈ leftDownWalk J k (by omega) →
      u.val ≤ k ∨ u.val = 2 * J := by
    intro k; induction k with
    | zero => intro _ u hu; simp only [leftDownWalk, List.mem_cons, List.not_mem_nil,
        or_false] at hu; rcases hu with rfl | rfl <;> dsimp <;> omega
    | succ k ih =>
      intro hk u hu; rcases List.mem_cons.mp hu with rfl | hm
      · left; dsimp; omega
      · rcases ih (by omega) u hm with h1 | h2 <;> [left; right] <;> omega
  have hlen_eq : ∀ k (hk : k < J), (pathEdges (leftDownWalk J k (by omega))).length = k + 1 := by
    intro k; induction k with
    | zero => intro _; simp [leftDownWalk]
    | succ k ih =>
      intro hk
      have hne : leftDownWalk J k (by omega) ≠ [] := by cases k <;> simp [leftDownWalk]
      obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hne
      have hpe : pathEdges (leftDownWalk J (k + 1) (by omega)) =
          (⟨k + 1, by omega⟩, b) :: pathEdges (leftDownWalk J k (by omega)) := by
        change pathEdges (⟨k + 1, by omega⟩ :: leftDownWalk J k (by omega)) = _
        rw [hbs, pathEdges_cons_cons]
      rw [hpe, List.length_cons, ih (by omega)]
  suffices hall : ∀ k (hk : k < J),
      let γ := leftDownWalk J k (by omega)
      IsProposalPath N' γ ∧ γ.head? = some ⟨k, by omega⟩ ∧ γ.getLast? = some ⟨2 * J, by omega⟩ ∧
        pathElev (bimodalH J) γ = bimodalH J ⟨k, by omega⟩ ∧ γ.Nodup ∧ (pathEdges γ).length ≤ J ∧
        ∀ e ∈ pathEdges γ, bimodalH J e.2 < bimodalH J e.1 ∧
          bimodalH J e.1 ≤ bimodalH J ⟨k, by omega⟩ ∧ (1 / 4 : ℝ) ≤ N' e.1 e.2 ∧ e.1.val < J from
    hall a ha
  intro k; induction k with
  | zero =>
    intro hk
    refine ⟨(isProposalPath_iff _ _).mpr ⟨List.cons_ne_nil _ _,
        List.isChain_cons_cons.mpr ⟨by linarith, List.isChain_singleton _⟩⟩,
      rfl, rfl, ?_, ?_, by rw [hlen_eq 0 hk]; omega, fun e he ↦ ?_⟩
    · simp only [leftDownWalk, pathElev_cons_cons, pathElev_singleton, bimodalH_zero hJ1,
        bimodalH_last J]; exact max_eq_left (by linarith)
    · exact List.nodup_cons.mpr ⟨by simp [Fin.ext_iff]; omega, List.nodup_singleton _⟩
    · simp only [leftDownWalk, pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he
      subst he; dsimp
      change bimodalH J ⟨2 * J, by omega⟩ < bimodalH J ⟨0, by omega⟩ ∧
        bimodalH J ⟨0, by omega⟩ ≤ bimodalH J ⟨0, by omega⟩ ∧
        1 / 4 ≤ N' ⟨0, by omega⟩ ⟨2 * J, by omega⟩ ∧ 0 < J
      rw [bimodalH_last J, bimodalH_zero hJ1]; exact ⟨by linarith, le_rfl, hjump, by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨hpath, hhead, hlast, helev, hnd, _, hedges⟩ := ih (by omega)
    have hne : leftDownWalk J k (by omega) ≠ [] := ((isProposalPath_iff _ _).mp hpath).1
    obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hne
    have hb : b = ⟨k, by omega⟩ := by rw [hbs] at hhead; simpa using hhead
    subst hb
    have hstep_N : (1 / 4 : ℝ) ≤ N' ⟨k + 1, by omega⟩ ⟨k, by omega⟩ := by
      linarith [hN'_ge ⟨k + 1, by omega⟩ ⟨k, by omega⟩,
        bimodalProposal_eq_half hJ1 (i := ⟨k + 1, by omega⟩) (j := ⟨k, by omega⟩) (by dsimp; omega)]
    have hH_lt : bimodalH J ⟨k, by omega⟩ < bimodalH J ⟨k + 1, by omega⟩ := by
      rw [bimodalH_left_val (by dsimp; omega) hJ, bimodalH_left_val (by dsimp; omega) hJ]
      push_cast; linarith
    have hpe : pathEdges (leftDownWalk J (k + 1) (by omega)) =
        (⟨k + 1, by omega⟩, ⟨k, by omega⟩) :: pathEdges (leftDownWalk J k (by omega)) := by
      change pathEdges (⟨k + 1, by omega⟩ :: leftDownWalk J k (by omega)) = _
      rw [hbs, pathEdges_cons_cons]
    refine ⟨(isProposalPath_iff _ _).mpr ⟨List.cons_ne_nil _ _, ?_⟩, rfl, ?_, ?_, ?_,
      by rw [hlen_eq (k + 1) hk]; omega, fun e he ↦ ?_⟩
    · change (⟨k + 1, by omega⟩ :: leftDownWalk J k (by omega)).IsChain _
      rw [hbs, List.isChain_cons_cons]
      exact ⟨by linarith, hbs ▸ ((isProposalPath_iff _ _).mp hpath).2⟩
    · change (⟨k + 1, by omega⟩ :: leftDownWalk J k (by omega)).getLast? = _
      rw [List.getLast?_cons_of_ne_nil hne, hlast]
    · change pathElev (bimodalH J) (⟨k + 1, by omega⟩ :: leftDownWalk J k (by omega)) = _
      rw [hbs, pathElev_cons_cons, ← hbs, helev]; exact max_eq_left hH_lt.le
    · refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, hnd⟩
      rcases hmem k (by omega) ⟨k + 1, by omega⟩ hm with h1 | h2
      · dsimp at h1; omega
      · dsimp at h2; omega
    · rw [hpe, List.mem_cons] at he
      rcases he with rfl | hm
      · dsimp; exact ⟨hH_lt, le_rfl, hstep_N, by omega⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hedges e hm
        exact ⟨h1, h2.trans hH_lt.le, h3, h4⟩

/-- Strictly downhill path from any state $z \in \{-J, \ldots, J\}$ to the global minimum $2J$. -/
private def bimodalDownhillPath (J : ℕ) (z : Fin (2 * J + 1)) : List (Fin (2 * J + 1)) :=
  if h : z.val < J then leftDownWalk J z.val (by omega)
  else upWalk J z.val (2 * J - z.val) (by omega)

private lemma bimodalDownhillPath_props {J : ℕ} (hJ : 2 ≤ J) (z : Fin (2 * J + 1)) :
    let N' := piQMix (1 / 2 : ℝ) ((bimodalSwap J).permMatrix ℝ) (bimodalProposal J)
    let γ := bimodalDownhillPath J z
    IsProposalPath N' γ ∧ γ.head? = some z ∧ γ.getLast? = some ⟨2 * J, by omega⟩ ∧
      pathElev (bimodalH J) γ = bimodalH J z ∧ γ.Nodup ∧ (pathEdges γ).length ≤ J ∧
      ∀ e ∈ pathEdges γ, bimodalH J e.2 < bimodalH J e.1 ∧
        bimodalH J e.1 ≤ bimodalH J z ∧ (1 / 4 : ℝ) ≤ N' e.1 e.2 ∧
        (z.val < J → e.1.val < J) ∧ (J ≤ z.val → J ≤ e.1.val) := by
  have hJ1 : 1 ≤ J := by omega
  by_cases hz : z.val < J
  · simp only [bimodalDownhillPath, dite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := leftDownWalk_props hJ z.val hz
    exact ⟨h1, h2, h3, h4, h5, h6, fun e he ↦
      let ⟨a, b, c, d⟩ := h7 e he; ⟨a, b, c, fun _ ↦ d, fun h ↦ by omega⟩⟩
  · simp only [bimodalDownhillPath, dite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
    set N := bimodalProposal J; set Q := (bimodalSwap J).permMatrix ℝ
    set N' := piQMix (1 / 2 : ℝ) Q N
    have hN'_ge : ∀ u v, (1 / 2 : ℝ) * N u v ≤ N' u v := fun u v ↦ by
      rw [show N' u v = (1 / 2 : ℝ) * N u v + (1 - 1 / 2) * N (bimodalSwap J u) (bimodalSwap J v) by
        simp [N', Q, piQMix_apply, permMatrix_mul_mul_permMatrix_apply (bimodalSwap_involutive J)]]
      linarith [mul_nonneg (show (0 : ℝ) ≤ 1 - 1 / 2 by norm_num)
        ((isStochasticMatrix_bimodalProposal J).nonneg (bimodalSwap J u) (bimodalSwap J v))]
    have hNp := (isProposalPath_iff _ _).mp
      (isProposalPath_upWalk hJ1 z.val (2 * J - z.val) (by omega))
    have hhead : (upWalk J z.val (2 * J - z.val) (by omega)).head? = some z := by
      rw [upWalk_head?]
    have hlast : (upWalk J z.val (2 * J - z.val) (by omega)).getLast? = some ⟨2 * J, by omega⟩ := by
      rw [upWalk_getLast?]; exact congrArg some (Fin.ext (by dsimp; omega))
    have helev :
        pathElev (bimodalH J) (upWalk J z.val (2 * J - z.val) (by omega)) = bimodalH J z := by
      refine le_antisymm ((pathElev_le_iff hNp.1).mpr fun u hu ↦ ?_)
        (le_pathElev_of_mem (List.mem_of_head? hhead))
      rcases eq_or_lt_of_le (upWalk_mem_bounds J z.val _ _ hu).1 with heq | hlt
      · rw [show u = z from Fin.ext heq.symm]
      · exact (bimodalH_right_strictAnti (by omega) hlt).le
    have hlen : (pathEdges (upWalk J z.val (2 * J - z.val) (by omega))).length ≤ J := by
      rw [length_pathEdges, upWalk_length]; omega
    refine ⟨(isProposalPath_iff _ _).mpr
        ⟨hNp.1, hNp.2.imp fun {u v} huv ↦ lt_of_lt_of_le (by linarith) (hN'_ge u v)⟩,
      hhead, hlast, helev, upWalk_nodup J z.val _ _, hlen, fun e he ↦ ?_⟩
    obtain ⟨hdiff, hlo, _⟩ := upWalk_edges J z.val (2 * J - z.val) (by omega) he
    have hHle : bimodalH J e.1 ≤ bimodalH J z := by
      rcases eq_or_lt_of_le hlo with heq | hlt
      · rw [show e.1 = z from Fin.ext heq.symm]
      · exact (bimodalH_right_strictAnti (by omega) hlt).le
    exact ⟨bimodalH_right_strictAnti (by omega) (by omega), hHle,
      by linarith [hN'_ge e.1 e.2, bimodalProposal_eq_half hJ1 (i := e.1) (j := e.2) (by omega)],
      fun h ↦ by omega, fun _ ↦ by omega⟩

/-- For all $J \ge 2$, the critical height of the projected bimodal chain
$\overline{(P_\beta)}_{1/2}(Q_\psi)$ equals $0$. -/
theorem bimodal_projected_criticalHeight_eq_zero {J : ℕ} (hJ : 2 ≤ J) :
    criticalHeight (piQMix (1 / 2 : ℝ) ((bimodalSwap J).permMatrix ℝ) (bimodalProposal J))
      (bimodalH J) = 0 := by
  set N' := piQMix (1 / 2 : ℝ) ((bimodalSwap J).permMatrix ℝ) (bimodalProposal J)
  apply le_antisymm _ (criticalHeight_nonneg _ _)
  rw [criticalHeight_def, bimodalH_inf' J]
  have hN'symm : N'.IsSymm :=
    isSymm_piQMix_perm (isSymm_bimodalProposal J) (bimodalSwap_involutive J) (1 / 2)
  have hme : ∀ x y : Fin (2 * J + 1), minimaxElev N' (bimodalH J) x y ≤
      max (bimodalH J x) (bimodalH J y) := by
    intro x y
    have hx := bimodalDownhillPath_props hJ x; have hy := bimodalDownhillPath_props hJ y
    have hcat := isProposalPath_append_of_getLast?_eq_head? hx.1
      (isProposalPath_reverse_of_isSymm hN'symm hy.1) hx.2.2.1
      (by rw [List.head?_reverse, hy.2.2.1])
    refine (minimaxElev_le_pathElev hcat.1 (hcat.2.1.trans hx.2.1)
      (hcat.2.2.trans (by rw [List.getLast?_reverse, hy.2.1]))).trans ?_
    rw [pathElev_le_iff ((isProposalPath_iff _ _).mp hcat.1).1]; intro z hz
    rcases List.mem_append.mp hz with hzx | hzy
    · exact ((le_pathElev_of_mem hzx).trans_eq hx.2.2.2.1).trans (le_max_left _ _)
    · exact ((le_pathElev_of_mem (List.mem_reverse.mp (List.mem_of_mem_tail hzy))).trans_eq
        hy.2.2.2.1).trans (le_max_right _ _)
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (2 * J + 1) × Fin (2 * J + 1) ↦
      minimaxElev N' (bimodalH J) p.1 p.2 - bimodalH J p.1 - bimodalH J p.2) ≤ (J : ℝ) + 1 := by
    refine Finset.sup'_le _ _ fun ⟨x, y⟩ _ ↦ ?_
    have h1 := hme x y; have h2 := bimodalH_ge_min J x; have h3 := bimodalH_ge_min J y
    rcases le_total (bimodalH J x) (bimodalH J y) with h | h
    · rw [max_eq_right h] at h1; linarith
    · rw [max_eq_left h] at h1; linarith
  linarith

/-- Proposition 7.2 (part 1): in the bimodal example ($J \ge 2$), the projected Metropolis–Hastings
chain has subexponential relaxation time,
$\lim_{\beta \to \infty} \beta^{-1} \ln t_{\mathrm{rel}}(\overline{(P_\beta)}_{1/2}(Q)) = 0$. -/
theorem bimodal_projected_relaxation_log_limit {J : ℕ} (hJ : 2 ≤ J) :
    Tendsto (fun β : ℝ ↦ (1 / β) * Real.log (1 /
      (piQMix (1 / 2 : ℝ) ((bimodalSwap J).permMatrix ℝ)
        (mhMatrix (bimodalProposal J) (bimodalH J) β)).spectralGap))
      atTop (𝓝 0) := by
  have hJ1 : 1 ≤ J := by omega
  have _ : Nontrivial (Fin (2 * J + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  set N' := piQMix (1 / 2 : ℝ) ((bimodalSwap J).permMatrix ℝ) (bimodalProposal J)
  have hlim := tendsto_div_log_inv_spectralGap_mhMatrix
    (isStochasticMatrix_piQMix_mem_Icc ⟨by norm_num, by norm_num⟩ (isStochasticMatrix_permMatrix _)
      (isStochasticMatrix_bimodalProposal J))
    (isSymm_piQMix_perm (isSymm_bimodalProposal J) (bimodalSwap_involutive J) (1 / 2))
    (isIrreducible_piQMix_perm (isIrreducible_bimodalProposal J) (bimodalSwap_involutive J)
      ⟨by norm_num, by norm_num⟩) (bimodalH J)
  rw [bimodal_projected_criticalHeight_eq_zero hJ] at hlim
  exact hlim.congr fun β ↦ by
    rw [piQMix_mhMatrix_eq (bimodalProposal J) (bimodalH J)
      (bimodalSwap_involutive J) (bimodalH_bimodalSwap hJ1)]

/-- Proposition 7.2 (part 2): in the bimodal example ($J \ge 2$), the original Metropolis–Hastings
chain has exponential relaxation time with rate $J$,
$\lim_{\beta \to \infty} \beta^{-1} \ln t_{\mathrm{rel}}(P_\beta) = J$. -/
theorem bimodal_mh_relaxation_log_limit {J : ℕ} (hJ : 2 ≤ J) :
    Tendsto (fun β : ℝ ↦ (1 / β) * Real.log (1 /
      (mhMatrix (bimodalProposal J) (bimodalH J) β).spectralGap))
      atTop (𝓝 (J : ℝ)) := by
  have _ : Nontrivial (Fin (2 * J + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hlim := tendsto_div_log_inv_spectralGap_mhMatrix (isStochasticMatrix_bimodalProposal J)
    (isSymm_bimodalProposal J) (isIrreducible_bimodalProposal J) (bimodalH J)
  rwa [bimodal_criticalHeight_eq hJ] at hlim

/-- Proposition 7.3 (sharp quadratic bound): for $J \ge 2$ and all $\beta \ge 0$, direct downhill
canonical paths to the global minimum yield
$t_{\mathrm{rel}}(\overline{(P_\beta)}_{1/2}(Q)) \le 4 J^2$, uniformly in $\beta$. -/
theorem bimodal_projected_relaxation_le_four_mul_sq {J : ℕ} (hJ : 2 ≤ J) {β : ℝ} (hβ : 0 ≤ β) :
    1 / (piQMix (1 / 2 : ℝ) ((bimodalSwap J).permMatrix ℝ)
      (mhMatrix (bimodalProposal J) (bimodalH J) β)).spectralGap ≤ 4 * (J : ℝ) ^ 2 := by
  have hJ1 : 1 ≤ J := by omega
  have _ : Nontrivial (Fin (2 * J + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  set N' := piQMix (1 / 2 : ℝ) ((bimodalSwap J).permMatrix ℝ) (bimodalProposal J)
  set M := mhMatrix N' (bimodalH J) β; set π := gibbsDist (bimodalH J) β
  rw [piQMix_mhMatrix_eq (bimodalProposal J) (bimodalH J)
    (bimodalSwap_involutive J) (bimodalH_bimodalSwap hJ1) (1 / 2) β]
  have hMst : IsStochasticMatrix M := isStochasticMatrix_mhMatrix
    (isStochasticMatrix_piQMix_mem_Icc (α := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
      (isStochasticMatrix_permMatrix _) (isStochasticMatrix_bimodalProposal J)) (bimodalH J) β
  have hMrev := isReversibleMeasure_mhMatrix
    (isSymm_piQMix_perm (isSymm_bimodalProposal J) (bimodalSwap_involutive J) (1 / 2))
    (bimodalH J) β
  have hMstat := hMrev.isStationaryMeasure hMst
  have hπfull := fullSupportProbDist_gibbsDist (bimodalH J) β
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hgap_lb : 1 / (4 * (J : ℝ) ^ 2) ≤ M.spectralGap := by
    rw [Matrix.le_spectralGap_iff_forall_mul_l2Var_le hMst hMrev hπfull.isProbDist hπfull.pos]
    intro f
    set g : Fin (2 * J + 1) := ⟨2 * J, by omega⟩
    set w : Fin (2 * J + 1) × Fin (2 * J + 1) → ℝ :=
      fun e ↦ π e.1 * M e.1 e.2 * (f e.1 - f e.2) ^ 2
    have hw_nn : ∀ e, 0 ≤ w e := fun e ↦
      mul_nonneg (mul_nonneg (hπfull.nonneg e.1) (hMst.nonneg e.1 e.2)) (sq_nonneg _)
    set Edown : Finset (Fin (2 * J + 1) × Fin (2 * J + 1)) :=
      Finset.univ.filter fun e ↦ bimodalH J e.2 < bimodalH J e.1
    set Eleft : Finset (Fin (2 * J + 1) × Fin (2 * J + 1)) := Edown.filter fun e ↦ e.1.val < J
    set Eright : Finset (Fin (2 * J + 1) × Fin (2 * J + 1)) := Edown.filter fun e ↦ J ≤ e.1.val
    have hEdown_le : ∑ e ∈ Edown, w e ≤ M.dirichletEnergy π f := by
      set Eup := Edown.image Prod.swap
      have hdisj : Disjoint Edown Eup := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        rw [Finset.mem_filter] at h1
        rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩
        rw [Finset.mem_filter] at he'
        have : e.1 = e'.2 ∧ e.2 = e'.1 := by
          cases e; cases e'
          simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
          exact ⟨heq.1.symm, heq.2.symm⟩
        rw [this.1, this.2] at h1; linarith [h1.2, he'.2]
      have hsymm : ∑ e ∈ Eup, w e = ∑ e ∈ Edown, w e := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        dsimp only [w, Prod.swap]
        rw [show π e.2 * M e.2 e.1 = π e.1 * M e.1 e.2 from (hMrev e.1 e.2).symm]; ring
      have htot := Finset.sum_le_univ_sum_of_nonneg (s := Edown ∪ Eup) hw_nn
      rw [Finset.sum_union hdisj, hsymm, Fintype.sum_prod_type] at htot
      rw [Matrix.dirichletEnergy_eq_half_sum_sq_sub hMst hMstat f]; linarith
    have hterm : ∀ z : Fin (2 * J + 1), π z * (f z - f g) ^ 2 ≤
        4 * (J : ℝ) * (if z.val < J then ∑ e ∈ Eleft, w e else ∑ e ∈ Eright, w e) := by
      intro z
      have hp := bimodalDownhillPath_props hJ z
      set γ := bimodalDownhillPath J z
      obtain ⟨hnd_e, hne_e⟩ := nodup_pathEdges_of_nodup hp.2.2.2.2.1
      have hcs : (f z - f g) ^ 2 ≤
          (J : ℝ) * ((pathEdges γ).map fun e ↦ (f e.2 - f e.1) ^ 2).sum :=
        sq_sub_le_of_pathEdges f hp.2.1 hp.2.2.1 (by exact_mod_cast hp.2.2.2.2.2.1)
      have hlist : π z * ((pathEdges γ).map fun e ↦ (f e.2 - f e.1) ^ 2).sum ≤
          4 * ((pathEdges γ).map w).sum := by
        rw [mul_list_sum, mul_list_sum, List.map_map, List.map_map]
        refine list_sum_map_le fun e he ↦ ?_
        dsimp only [Function.comp_apply]
        obtain ⟨hHlt, hHle, hN'ge, _, _⟩ := hp.2.2.2.2.2.2 e he
        have hπ_le : π z ≤ π e.1 := by
          dsimp only [π]; rw [gibbsDist_apply, gibbsDist_apply]
          exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
            (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).le
        have hM_ge : (1 / 4 : ℝ) ≤ M e.1 e.2 := by
          rw [show M e.1 e.2 = N' e.1 e.2 * min 1 (Real.exp (β * (bimodalH J e.1 - bimodalH J e.2)))
            from mhMatrix_apply_of_ne N' (bimodalH J) β (hne_e e he),
            min_eq_left (Real.one_le_exp (mul_nonneg hβ (by linarith))), mul_one]
          exact hN'ge
        have hπ_mul : π z ≤ 4 * (π e.1 * M e.1 e.2) := by
          linarith [mul_le_mul_of_nonneg_left hM_ge (hπfull.nonneg e.1)]
        rw [show (f e.2 - f e.1) ^ 2 = (f e.1 - f e.2) ^ 2 by ring]; dsimp only [w]
        calc π z * (f e.1 - f e.2) ^ 2 ≤ (4 * (π e.1 * M e.1 e.2)) * (f e.1 - f e.2) ^ 2 :=
              mul_le_mul_of_nonneg_right hπ_mul (sq_nonneg _)
          _ = 4 * (π e.1 * M e.1 e.2 * (f e.1 - f e.2) ^ 2) := by ring
      have hsub : ((pathEdges γ).map w).sum ≤
          if z.val < J then ∑ e ∈ Eleft, w e else ∑ e ∈ Eright, w e := by
        rw [← List.sum_toFinset w hnd_e]; split_ifs with hz
        · exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ by
            obtain ⟨hHlt, _, _, hL, _⟩ := hp.2.2.2.2.2.2 e (List.mem_toFinset.mp he)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHlt⟩, hL hz⟩)
            (fun e _ _ ↦ hw_nn e)
        · exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ by
            obtain ⟨hHlt, _, _, _, hR⟩ := hp.2.2.2.2.2.2 e (List.mem_toFinset.mp he)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHlt⟩,
              hR (by omega)⟩) (fun e _ _ ↦ hw_nn e)
      have h1 := mul_le_mul_of_nonneg_left hcs (hπfull.nonneg z)
      have h2 := mul_le_mul_of_nonneg_left hlist hJpos.le
      nlinarith
    set Lset : Finset (Fin (2 * J + 1)) := Finset.univ.filter fun z ↦ z.val < J
    set Rset : Finset (Fin (2 * J + 1)) := Finset.univ.filter fun z ↦ J ≤ z.val ∧ z.val < 2 * J
    have hLcard : Lset.card = J := by
      simpa using Finset.card_bij (s := Lset) (t := (Finset.univ : Finset (Fin J)))
        (fun z hz ↦ ⟨z.val, (Finset.mem_filter.mp hz).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
    have hRcard : Rset.card = J := by
      simpa using Finset.card_bij (s := Rset) (t := (Finset.univ : Finset (Fin J)))
        (fun z hz ↦ ⟨z.val - J, by have := (Finset.mem_filter.mp hz).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ Fin.ext (by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
          have : a.val - J = b.val - J := by simpa [Fin.ext_iff] using h
          omega))
        (fun k _ ↦ ⟨⟨J + k.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
          by ext; dsimp; omega⟩)
    have hvar_le : l2Var π f ≤ ∑ z : Fin (2 * J + 1), π z * (f z - f g) ^ 2 := by
      rw [← l2Var_sub_const hπfull.isProbDist f (f g), l2Var_def, l2Inner_def]
      rw [Finset.sum_congr rfl fun z _ ↦ (by ring : π z * ((f z - f g) * (f z - f g)) =
        π z * (f z - f g) ^ 2)]
      linarith [sq_nonneg (l2Inner π (fun z ↦ f z - f g) (fun _ ↦ 1))]
    have hsplit : ∑ z : Fin (2 * J + 1), π z * (f z - f g) ^ 2 =
        (∑ z ∈ Lset, π z * (f z - f g) ^ 2) + ∑ z ∈ Rset, π z * (f z - f g) ^ 2 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g), sub_self, zero_pow two_ne_zero,
        mul_zero, add_zero, ← Finset.sum_union (Finset.disjoint_left.mpr fun z h1 h2 ↦ by
          simp only [Lset, Rset, Finset.mem_filter] at h1 h2; omega)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext z; simp only [Lset, Rset, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
        Finset.mem_union, Finset.mem_filter, true_and, Fin.ext_iff]; dsimp [g]; omega
    have hLsum : ∑ z ∈ Lset, π z * (f z - f g) ^ 2 ≤ 4 * (J : ℝ) ^ 2 * ∑ e ∈ Eleft, w e := by
      have h1 : ∑ z ∈ Lset, π z * (f z - f g) ^ 2 ≤
          ∑ _z ∈ Lset, 4 * (J : ℝ) * ∑ e ∈ Eleft, w e :=
        Finset.sum_le_sum fun z hz ↦ by
          have := hterm z
          rwa [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hz).2 h] at this
      simp only [Finset.sum_const, hLcard, nsmul_eq_mul] at h1; nlinarith
    have hRsum : ∑ z ∈ Rset, π z * (f z - f g) ^ 2 ≤ 4 * (J : ℝ) ^ 2 * ∑ e ∈ Eright, w e := by
      have h1 : ∑ z ∈ Rset, π z * (f z - f g) ^ 2 ≤
          ∑ _z ∈ Rset, 4 * (J : ℝ) * ∑ e ∈ Eright, w e :=
        Finset.sum_le_sum fun z hz ↦ by
          have := hterm z; have hn : ¬ z.val < J := by have := (Finset.mem_filter.mp hz).2; omega
          rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hn] at this
      simp only [Finset.sum_const, hRcard, nsmul_eq_mul] at h1; nlinarith
    have hEsplit : (∑ e ∈ Eleft, w e) + ∑ e ∈ Eright, w e = ∑ e ∈ Edown, w e := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        simp only [Eleft, Eright, Finset.mem_filter] at h1 h2; omega)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e; simp only [Eleft, Eright, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun he ↦
        (lt_or_ge e.1.val J).elim (fun h ↦ Or.inl ⟨he, h⟩) (fun h ↦ Or.inr ⟨he, h⟩)⟩
    have hvar_final : l2Var π f ≤ 4 * (J : ℝ) ^ 2 * M.dirichletEnergy π f := by
      calc l2Var π f
          ≤ (∑ z ∈ Lset, π z * (f z - f g) ^ 2) + ∑ z ∈ Rset, π z * (f z - f g) ^ 2 := by
            rw [← hsplit]; exact hvar_le
        _ ≤ 4 * (J : ℝ) ^ 2 * ∑ e ∈ Eleft, w e + 4 * (J : ℝ) ^ 2 * ∑ e ∈ Eright, w e :=
            add_le_add hLsum hRsum
        _ = 4 * (J : ℝ) ^ 2 * ∑ e ∈ Edown, w e := by rw [← mul_add, hEsplit]
        _ ≤ 4 * (J : ℝ) ^ 2 * M.dirichletEnergy π f :=
            mul_le_mul_of_nonneg_left hEdown_le (by positivity)
    calc 1 / (4 * (J : ℝ) ^ 2) * l2Var π f
        ≤ 1 / (4 * (J : ℝ) ^ 2) * (4 * (J : ℝ) ^ 2 * M.dirichletEnergy π f) :=
          mul_le_mul_of_nonneg_left hvar_final (by positivity)
      _ = M.dirichletEnergy π f := by field_simp [hJpos.ne']
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hgap_lb)]
  calc (1 : ℝ) = 4 * (J : ℝ) ^ 2 * (1 / (4 * (J : ℝ) ^ 2)) := by field_simp [hJpos.ne']
    _ ≤ 4 * (J : ℝ) ^ 2 * M.spectralGap := mul_le_mul_of_nonneg_left hgap_lb (by positivity)

/-- Proposition 7.3 (polynomial relaxation-time bound from [I94]): for $J \ge 2$ and $\beta \ge 0$,
$t_{\mathrm{rel}}(\overline{(P_\beta)}_{1/2}(Q)) \le (2J^2 - J)(4J + 2) \cdot 4 =
\mathcal{O}(J^3)$. -/
theorem bimodal_projected_relaxation_le_cubic {J : ℕ} (hJ : 2 ≤ J) {β : ℝ} (hβ : 0 ≤ β) :
    1 / (piQMix (1 / 2 : ℝ) ((bimodalSwap J).permMatrix ℝ)
      (mhMatrix (bimodalProposal J) (bimodalH J) β)).spectralGap ≤
      (2 * (J : ℝ) ^ 2 - J) * (4 * J + 2) * 4 := by
  have hJ2 : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  exact (bimodal_projected_relaxation_le_four_mul_sq hJ hβ).trans (by nlinarith)

end DiscreteBimodalExample

end Papers.arxiv_2411_08295
