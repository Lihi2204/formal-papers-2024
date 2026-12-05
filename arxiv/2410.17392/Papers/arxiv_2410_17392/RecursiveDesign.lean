module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Rios, Jie Xu, "Experimental
   Designs for Optimizing Last-Mile Delivery", arXiv:2410.17392 (v1),
   https://arxiv.org/abs/2410.17392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17392.BayesianDOptimality

/-!
# Recursive Construction of Optimal Half-Fractional Designs

Formalization of Algorithm 1, Theorem 3, and Table 1 from Section 3.1 and the
Appendix of Nicholas Rios and Jie Xu, *Experimental Designs for Optimizing Last-Mile Delivery*
(`arXiv:2410.17392v1`):

1. **Algorithm 1 (`alg1Row`, `alg1Perm`, `alg1Design`)**:
   Given a $B$-row fractional design $D_{m-1}$ on $k = m - 1$ components, Algorithm 1 rotates each
   row $\mathbf{a}_b$ through all $k$ cyclic shifts and prepends vertex $0$ (1-indexed vertex $1$)
   while shifting the remaining vertex labels by $+1$, producing a $(B \cdot k)$-row design on
   $k + 1 = m$ components.
2. **Theorem 3 (`thm_recursivedesign`, `thm_recursivedesign_phi_optimal`,
   `thm_recursivedesign_of_strictConcave_optimal`, `thm_recursivedesign_of_bayesD_optimal`)**:
   If $D$ is a $B$-row fractional design of Hamiltonian tours on $k \ge 3$ components whose
   normalized moment matrix equals `fullMomentFormula k` (in particular, any design optimal under
   a strictly concave edge-permutation-invariant criterion or isotropic Bayesian $D$-optimality),
   then the $(B \cdot k)$-row design `alg1Design D` produced by Algorithm 1 has normalized moment
   matrix equal to `fullMomentFormula (k + 1)`, is $\phi$-optimal for every concave
   edge-permutation-invariant criterion $\phi$ on $k + 1$ components, and achieves relative
   Bayesian $D$-efficiency equal to `1`.
3. **Table 1 (`table1DesignM5`, `table1DesignM5_isHamiltonianTour`,
   `table1DesignM5_momentMatrix`, `table1DesignM5_bayesD_optimal`)**:
   Verification that the 6-row half-fractional design in $m = 5$ components from Table 1 consists
   of Hamiltonian tours, has normalized moment matrix equal to `fullMomentFormula 5`, and is
   therefore $\phi$-optimal and Bayesian $D$-optimal.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2410_17392

/-! ### 1. Algorithm 1: Recursive Generation of Fractional Designs -/

/-- The `r`-th row of block $U_b$ in Algorithm 1, obtained by
prepending vertex `0` to the `r`-step cyclic shift of tour `a : Fin k → Fin k` lifted by
`Fin.succ`. -/
def alg1Row {k : ℕ} (a : Fin k → Fin k) (r : Fin k) : Fin (k + 1) → Fin (k + 1) :=
  Fin.cases 0 (fun j ↦ (tourShift r.1 a j).succ)

theorem alg1Row_def {k : ℕ} (a : Fin k → Fin k) (r : Fin k) :
    alg1Row a r = Fin.cases 0 (fun j ↦ (tourShift r.1 a j).succ) := by
  rfl

@[simp]
theorem alg1Row_zero {k : ℕ} (a : Fin k → Fin k) (r : Fin k) :
    alg1Row a r 0 = 0 := by
  rfl

@[simp]
theorem alg1Row_succ {k : ℕ} (a : Fin k → Fin k) (r j : Fin k) :
    alg1Row a r j.succ = (tourShift r.1 a j).succ := by
  simp [alg1Row]

private def rotIdx {k : ℕ} (r j : Fin k) : Fin k :=
  ⟨(j.1 + r.1) % k, Nat.mod_lt _ r.pos⟩

private def rotInv {k : ℕ} (r s : Fin k) : Fin k :=
  ⟨(s.1 + k - r.1) % k, Nat.mod_lt _ r.pos⟩

private lemma tourShift_eq_rotIdx {k : ℕ} (a : Fin k → Fin k) (r j : Fin k) :
    tourShift r.1 a j = a (rotIdx r j) := by
  rw [tourShift_apply]
  rfl

private lemma rotIdx_rotInv {k : ℕ} (r s : Fin k) :
    rotIdx r (rotInv r s) = s := by
  ext
  simp only [rotIdx, rotInv, Nat.mod_add_mod]
  have hr : r.1 < k := r.2
  have hs : s.1 < k := s.2
  rw [show s.1 + k - r.1 + r.1 = s.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]

private lemma rotInv_rotIdx {k : ℕ} (r j : Fin k) :
    rotInv r (rotIdx r j) = j := by
  ext
  simp only [rotIdx, rotInv]
  have hr : r.1 < k := r.2
  have hj : j.1 < k := j.2
  by_cases hlt : j.1 + r.1 < k
  · rw [Nat.mod_eq_of_lt hlt, show j.1 + r.1 + k - r.1 = j.1 + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have hmod : (j.1 + r.1) % k = j.1 + r.1 - k := by
      have h1 : j.1 + r.1 = (j.1 + r.1 - k) + k := by omega
      have h2 : j.1 + r.1 - k < k := by omega
      have h3 := Nat.add_mod_right (j.1 + r.1 - k) k
      rw [← h1] at h3
      rw [h3, Nat.mod_eq_of_lt h2]
    rw [hmod, show j.1 + r.1 - k + k - r.1 = j.1 by omega, Nat.mod_eq_of_lt hj]

private lemma rotIdx_injective {k : ℕ} (r : Fin k) :
    Function.Injective (rotIdx r) :=
  Function.LeftInverse.injective (rotInv_rotIdx r)

private lemma rotIdx_cyclicNext {k : ℕ} (r j : Fin k) :
    rotIdx r (cyclicNext j) = cyclicNext (rotIdx r j) := by
  ext
  simp only [rotIdx, cyclicNext_def, Nat.mod_add_mod]
  congr 1
  omega

/-- Each row generated by Algorithm 1 from a Hamiltonian tour on `k` components is a Hamiltonian
tour on `k + 1` components. -/
theorem isHamiltonianTour_alg1Row {k : ℕ} {a : Fin k → Fin k}
    (ha : IsHamiltonianTour a) (r : Fin k) :
    IsHamiltonianTour (alg1Row a r) := by
  rw [isHamiltonianTour_iff] at ha ⊢
  refine Finite.injective_iff_bijective.mp ?_
  intro x y
  refine Fin.cases ?_ ?_ x
  · refine Fin.cases (fun _ ↦ rfl) ?_ y
    intro j hj
    rw [alg1Row_zero, alg1Row_succ] at hj
    exact absurd hj.symm (Fin.succ_ne_zero _)
  · intro i
    refine Fin.cases ?_ ?_ y
    · intro hi
      rw [alg1Row_succ, alg1Row_zero] at hi
      exact absurd hi (Fin.succ_ne_zero _)
    · intro j hij
      rw [alg1Row_succ, alg1Row_succ] at hij
      have hshift : tourShift r.1 a i = tourShift r.1 a j := Fin.succ_injective _ hij
      rw [tourShift_eq_rotIdx, tourShift_eq_rotIdx] at hshift
      exact congrArg Fin.succ (rotIdx_injective r (ha.1 hshift))

/-- Permutation bundling of `alg1Row` when the input tour is given as `a : Equiv.Perm (Fin k)`. -/
noncomputable def alg1Perm {k : ℕ} (a : Equiv.Perm (Fin k)) (r : Fin k) :
    Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (alg1Row (a : Fin k → Fin k) r)
    ((isHamiltonianTour_iff _).mp (isHamiltonianTour_alg1Row (isHamiltonianTour_perm a) r))

theorem alg1Perm_def {k : ℕ} (a : Equiv.Perm (Fin k)) (r : Fin k) :
    alg1Perm a r =
      Equiv.ofBijective (alg1Row (a : Fin k → Fin k) r)
        ((isHamiltonianTour_iff _).mp
          (isHamiltonianTour_alg1Row (isHamiltonianTour_perm a) r)) := by
  rfl

@[simp]
theorem coe_alg1Perm {k : ℕ} (a : Equiv.Perm (Fin k)) (r : Fin k) :
    (alg1Perm a r : Fin (k + 1) → Fin (k + 1)) = alg1Row (a : Fin k → Fin k) r := by
  rfl

@[simp]
theorem alg1Perm_apply {k : ℕ} (a : Equiv.Perm (Fin k)) (r : Fin k) (x : Fin (k + 1)) :
    alg1Perm a r x = alg1Row (a : Fin k → Fin k) r x := by
  rfl

/-- Algorithm 1 (`\label{Alg:getoptdesign}`, L155–169): maps a `B`-row design `D` on `k`
components to a `(B * k)`-row design on `k + 1` components by stacking the `k` cyclic-shift blocks
$U_1, \dots, U_B$. -/
def alg1Design {B k : ℕ} (D : Fin B → (Fin k → Fin k)) :
    Fin (B * k) → (Fin (k + 1) → Fin (k + 1)) :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    alg1Row (D p.1) p.2

theorem alg1Design_def {B k : ℕ} (D : Fin B → (Fin k → Fin k)) :
    alg1Design D =
      fun idx ↦
        let p := finProdFinEquiv.symm idx
        alg1Row (D p.1) p.2 := by
  rfl

@[simp]
theorem alg1Design_finProdFinEquiv {B k : ℕ} (D : Fin B → (Fin k → Fin k))
    (b : Fin B) (r : Fin k) :
    alg1Design D (finProdFinEquiv (b, r)) = alg1Row (D b) r := by
  simp [alg1Design]

theorem isHamiltonianTour_alg1Design {B k : ℕ} {D : Fin B → (Fin k → Fin k)}
    (hD : ∀ b : Fin B, IsHamiltonianTour (D b)) (idx : Fin (B * k)) :
    IsHamiltonianTour (alg1Design D idx) :=
  isHamiltonianTour_alg1Row (hD _) _

/-! ### 2. Edge Embeddings and Overlap Matrix Decomposition on `EdgePair (k + 1)` -/

/-- The undirected edge `(0, v.succ)` connecting the prepended vertex `0` to `v.succ` in
`EdgePair (k + 1)`. -/
def depotEdge {k : ℕ} (v : Fin k) : EdgePair (k + 1) :=
  ⟨(0, v.succ), Fin.succ_pos v⟩

theorem depotEdge_def {k : ℕ} (v : Fin k) :
    depotEdge v = ⟨(0, v.succ), Fin.succ_pos v⟩ := by
  rfl

@[simp]
theorem depotEdge_fst {k : ℕ} (v : Fin k) :
    (depotEdge v).1.1 = 0 := by
  rfl

@[simp]
theorem depotEdge_snd {k : ℕ} (v : Fin k) :
    (depotEdge v).1.2 = v.succ := by
  rfl

theorem depotEdge_injective {k : ℕ} : Function.Injective (@depotEdge k) := by
  intro u v h
  exact Fin.succ_injective _ (congrArg (fun e : EdgePair (k + 1) ↦ e.1.2) h)

@[simp]
theorem depotEdge_inj {k : ℕ} {u v : Fin k} :
    depotEdge u = depotEdge v ↔ u = v :=
  depotEdge_injective.eq_iff

/-- Lift of an undirected edge `e : EdgePair k` to `EdgePair (k + 1)` by shifting both endpoints via
`Fin.succ`. -/
def liftEdge {k : ℕ} (e : EdgePair k) : EdgePair (k + 1) :=
  ⟨(e.1.1.succ, e.1.2.succ), Fin.succ_lt_succ_iff.mpr e.2⟩

theorem liftEdge_def {k : ℕ} (e : EdgePair k) :
    liftEdge e = ⟨(e.1.1.succ, e.1.2.succ), Fin.succ_lt_succ_iff.mpr e.2⟩ := by
  rfl

@[simp]
theorem liftEdge_fst {k : ℕ} (e : EdgePair k) :
    (liftEdge e).1.1 = e.1.1.succ := by
  rfl

@[simp]
theorem liftEdge_snd {k : ℕ} (e : EdgePair k) :
    (liftEdge e).1.2 = e.1.2.succ := by
  rfl

theorem liftEdge_injective {k : ℕ} : Function.Injective (@liftEdge k) := by
  intro e₁ e₂ h
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.succ_injective _ (congrArg (fun e : EdgePair (k + 1) ↦ e.1.1) h)
  · exact Fin.succ_injective _ (congrArg (fun e : EdgePair (k + 1) ↦ e.1.2) h)

@[simp]
theorem liftEdge_inj {k : ℕ} {e₁ e₂ : EdgePair k} :
    liftEdge e₁ = liftEdge e₂ ↔ e₁ = e₂ :=
  liftEdge_injective.eq_iff

theorem depotEdge_ne_liftEdge {k : ℕ} (v : Fin k) (e : EdgePair k) :
    depotEdge v ≠ liftEdge e := by
  intro h
  have h1 : (0 : Fin (k + 1)) = e.1.1.succ :=
    congrArg (fun x : EdgePair (k + 1) ↦ x.1.1) h
  exact Fin.succ_ne_zero e.1.1 h1.symm

/-- Every edge in `EdgePair (k + 1)` is either incident to vertex `0` (`depotEdge v`) or lifted from
`EdgePair k` (`liftEdge e'`). -/
theorem edgePair_succ_eq_depotEdge_or_liftEdge {k : ℕ} (e : EdgePair (k + 1)) :
    (∃ v : Fin k, e = depotEdge v) ∨ (∃ e' : EdgePair k, e = liftEdge e') := by
  rcases e with ⟨⟨x, y⟩, hxy⟩
  revert hxy
  refine Fin.cases ?_ ?_ y
  · intro hxy
    exact absurd hxy (Fin.not_lt_zero x)
  · intro v
    refine Fin.cases ?_ ?_ x
    · intro _
      exact Or.inl ⟨v, rfl⟩
    · intro u huv
      exact Or.inr ⟨⟨(u, v), Fin.succ_lt_succ_iff.mp huv⟩, rfl⟩

theorem edgeOverlapMatrix_depotEdge_depotEdge {k : ℕ} (u v : Fin k) :
    edgeOverlapMatrix (k + 1) (depotEdge u) (depotEdge v) = if u = v then 0 else 1 := by
  rw [edgeOverlapMatrix_apply]
  have hnd : ¬ (depotEdge u).Disjoint (depotEdge v) := by
    rw [EdgePair.disjoint_iff]
    intro h
    exact h.1 rfl
  simp [depotEdge_inj, hnd]

theorem edgeOverlapMatrix_depotEdge_liftEdge {k : ℕ} (w : Fin k) (e : EdgePair k) :
    edgeOverlapMatrix (k + 1) (depotEdge w) (liftEdge e) = if e.Inc w then 1 else 2 := by
  rw [edgeOverlapMatrix_apply]
  have hne : depotEdge w ≠ liftEdge e := depotEdge_ne_liftEdge w e
  have hdisj : (depotEdge w).Disjoint (liftEdge e) ↔ ¬ e.Inc w := by
    rw [EdgePair.disjoint_iff, EdgePair.inc_iff]
    simp only [depotEdge_fst, depotEdge_snd, liftEdge_fst, liftEdge_snd, ne_eq,
      Fin.succ_inj, not_or]
    refine ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ?_⟩
    exact ⟨(Fin.succ_ne_zero _).symm, (Fin.succ_ne_zero _).symm, h.1, h.2⟩
  by_cases hinc : e.Inc w <;>
    simp only [hne, hdisj, hinc, ↓reduceIte, not_true_eq_false, not_false_eq_true]

theorem edgeOverlapMatrix_liftEdge_depotEdge {k : ℕ} (e : EdgePair k) (w : Fin k) :
    edgeOverlapMatrix (k + 1) (liftEdge e) (depotEdge w) = if e.Inc w then 1 else 2 := by
  rw [← edgeOverlapMatrix_transpose (k + 1), Matrix.transpose_apply,
    edgeOverlapMatrix_depotEdge_liftEdge]

theorem edgeOverlapMatrix_liftEdge_liftEdge {k : ℕ} (e₁ e₂ : EdgePair k) :
    edgeOverlapMatrix (k + 1) (liftEdge e₁) (liftEdge e₂) = edgeOverlapMatrix k e₁ e₂ := by
  rw [edgeOverlapMatrix_apply, edgeOverlapMatrix_apply]
  have hdisj : (liftEdge e₁).Disjoint (liftEdge e₂) ↔ e₁.Disjoint e₂ := by
    simp [EdgePair.disjoint_iff]
  simp [liftEdge_inj, hdisj]

/-! ### 3. Edge Membership in `alg1Row` and Block Gram Matrix Identities -/

private lemma cyclicNext_zero_succ {k : ℕ} (r : Fin k) :
    cyclicNext (0 : Fin (k + 1)) = (⟨0, r.pos⟩ : Fin k).succ := by
  have hk : 0 < k := r.pos
  ext
  simp only [cyclicNext_def, Fin.val_zero, zero_add, Fin.val_succ]
  exact Nat.mod_eq_of_lt (by omega : 1 < k + 1)

private lemma cyclicNext_succ_of_add_one_eq {k : ℕ} {j : Fin k} (hj : j.1 + 1 = k) :
    cyclicNext (j.succ : Fin (k + 1)) = 0 := by
  ext
  simp only [cyclicNext_def, Fin.val_succ, hj, Nat.mod_self, Fin.val_zero]

private lemma cyclicNext_succ_of_add_one_lt {k : ℕ} {j : Fin k} (hj : j.1 + 1 < k) :
    cyclicNext (j.succ : Fin (k + 1)) = (cyclicNext j).succ := by
  ext
  simp only [cyclicNext_def, Fin.val_succ]
  rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 + 1 < k + 1), Nat.mod_eq_of_lt hj]

private lemma rotIdx_zero {k : ℕ} (r : Fin k) :
    rotIdx r ⟨0, r.pos⟩ = r := by
  ext
  simp only [rotIdx, zero_add, Nat.mod_eq_of_lt r.2]

private lemma rotIdx_last {k : ℕ} (r : Fin k) :
    rotIdx r ⟨k - 1, Nat.sub_lt r.pos Nat.one_pos⟩ = cyclicPrev r := by
  have hk : 0 < k := r.pos
  ext
  simp only [rotIdx, cyclicPrev_def]
  congr 1
  omega

private lemma rotIdx_eq_cyclicPrev_iff {k : ℕ} (r j : Fin k) :
    rotIdx r j = cyclicPrev r ↔ j.1 + 1 = k := by
  rw [← rotIdx_last r, (rotIdx_injective r).eq_iff, Fin.ext_iff]
  simp only
  have hj : j.1 < k := j.2
  have hk : 0 < k := r.pos
  omega

private lemma rotIdx_ne_cyclicPrev_iff {k : ℕ} (r j : Fin k) :
    rotIdx r j ≠ cyclicPrev r ↔ j.1 + 1 < k := by
  rw [ne_eq, rotIdx_eq_cyclicPrev_iff]
  have hj : j.1 < k := j.2
  omega

/-- An Algorithm 1 row `alg1Row a r` traverses `depotEdge v` if and only if either the first visited
vertex `a r` or the last visited vertex `a (cyclicPrev r)` of the shifted block equals `v`. -/
theorem tourHasEdge_alg1Row_depotEdge_iff {k : ℕ} (a : Fin k → Fin k) (r v : Fin k) :
    tourHasEdge (alg1Row a r) (depotEdge v) ↔ a r = v ∨ a (cyclicPrev r) = v := by
  rw [tourHasEdge_iff]
  simp only [depotEdge_fst, depotEdge_snd]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · refine Fin.cases ?_ ?_ x hx
    · intro h0
      rw [alg1Row_zero, cyclicNext_zero_succ r, alg1Row_succ, tourShift_eq_rotIdx,
        rotIdx_zero] at h0
      rcases h0 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inl (Fin.succ_injective _ h2)
      · exact absurd h1.symm (Fin.succ_ne_zero v)
    · intro j hj
      by_cases hlast : j.1 + 1 = k
      · have hrot : rotIdx r j = cyclicPrev r := (rotIdx_eq_cyclicPrev_iff r j).mpr hlast
        rw [alg1Row_succ, cyclicNext_succ_of_add_one_eq hlast, alg1Row_zero,
          tourShift_eq_rotIdx, hrot] at hj
        rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 (Fin.succ_ne_zero _)
        · exact Or.inr (Fin.succ_injective _ h1)
      · have hlt : j.1 + 1 < k := by omega
        rw [alg1Row_succ, cyclicNext_succ_of_add_one_lt hlt, alg1Row_succ] at hj
        rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 (Fin.succ_ne_zero _)
        · exact absurd h2 (Fin.succ_ne_zero _)
  · rcases h with hr | hprev
    · refine ⟨0, Or.inl ⟨rfl, ?_⟩⟩
      rw [cyclicNext_zero_succ r, alg1Row_succ, tourShift_eq_rotIdx, rotIdx_zero, hr]
    · let j_last : Fin k := ⟨k - 1, Nat.sub_lt r.pos Nat.one_pos⟩
      have hlast : j_last.1 + 1 = k := Nat.sub_add_cancel r.pos
      refine ⟨j_last.succ, Or.inr ⟨?_, ?_⟩⟩
      · rw [alg1Row_succ, tourShift_eq_rotIdx, rotIdx_last, hprev]
      · rw [cyclicNext_succ_of_add_one_eq hlast, alg1Row_zero]

/-- An Algorithm 1 row `alg1Row a r` traverses `liftEdge e` if and only if `a` traverses `e` at some
cyclic step `s → cyclicNext s` other than the wrap-around step `s = cyclicPrev r` separated by the
insertion of vertex `0`. -/
theorem tourHasEdge_alg1Row_liftEdge_iff_exists {k : ℕ} (a : Fin k → Fin k)
    (r : Fin k) (e : EdgePair k) :
    tourHasEdge (alg1Row a r) (liftEdge e) ↔
      ∃ s : Fin k, s ≠ cyclicPrev r ∧
        ((a s = e.1.1 ∧ a (cyclicNext s) = e.1.2) ∨
          (a s = e.1.2 ∧ a (cyclicNext s) = e.1.1)) := by
  rw [tourHasEdge_iff]
  simp only [liftEdge_fst, liftEdge_snd]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨s, hs_ne, hs⟩ ↦ ?_⟩
  · refine Fin.cases ?_ ?_ x hx
    · intro h0
      rw [alg1Row_zero] at h0
      rcases h0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1.symm (Fin.succ_ne_zero _)
      · exact absurd h1.symm (Fin.succ_ne_zero _)
    · intro j hj
      by_cases hlast : j.1 + 1 = k
      · rw [alg1Row_succ, cyclicNext_succ_of_add_one_eq hlast, alg1Row_zero] at hj
        rcases hj with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact absurd h2.symm (Fin.succ_ne_zero _)
        · exact absurd h2.symm (Fin.succ_ne_zero _)
      · have hlt : j.1 + 1 < k := by omega
        rw [alg1Row_succ, cyclicNext_succ_of_add_one_lt hlt, alg1Row_succ,
          tourShift_eq_rotIdx, tourShift_eq_rotIdx, rotIdx_cyclicNext,
          Fin.succ_inj, Fin.succ_inj, Fin.succ_inj, Fin.succ_inj] at hj
        exact ⟨rotIdx r j, (rotIdx_ne_cyclicPrev_iff r j).mpr hlt, hj⟩
  · let j : Fin k := rotInv r s
    have hrot : rotIdx r j = s := rotIdx_rotInv r s
    have hlt : j.1 + 1 < k := (rotIdx_ne_cyclicPrev_iff r j).mp (hrot.symm ▸ hs_ne)
    refine ⟨j.succ, ?_⟩
    rw [alg1Row_succ, cyclicNext_succ_of_add_one_lt hlt, alg1Row_succ,
      tourShift_eq_rotIdx, tourShift_eq_rotIdx, rotIdx_cyclicNext, hrot,
      Fin.succ_inj, Fin.succ_inj, Fin.succ_inj, Fin.succ_inj]
    exact hs

private lemma mkEdgePair_of_lt' {m : ℕ} {i j : Fin m} (h : i ≠ j) (hij : i < j) :
    mkEdgePair h = ⟨(i, j), hij⟩ :=
  mkEdgePair_of_lt hij

private lemma mkEdgePair_of_gt' {m : ℕ} {i j : Fin m} (h : i ≠ j) (hij : j < i) :
    mkEdgePair h = ⟨(j, i), hij⟩ :=
  mkEdgePair_of_gt hij

private lemma mkEdgePair_congr {m : ℕ} {i₁ j₁ i₂ j₂ : Fin m}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (hi : i₁ = i₂) (hj : j₁ = j₂) :
    mkEdgePair h₁ = mkEdgePair h₂ := by
  subst hi hj
  rfl

private def tourStepEdge {k : ℕ} (hk : 2 ≤ k) (a : Equiv.Perm (Fin k)) (s : Fin k) :
    EdgePair k :=
  mkEdgePair (a.injective.ne (cyclicNext_ne_self hk s).symm)

private lemma tourStepEdge_eq_iff {k : ℕ} (hk : 2 ≤ k) (a : Equiv.Perm (Fin k))
    (s : Fin k) (e : EdgePair k) :
    tourStepEdge hk a s = e ↔
      (a s = e.1.1 ∧ a (cyclicNext s) = e.1.2) ∨
        (a s = e.1.2 ∧ a (cyclicNext s) = e.1.1) := by
  rcases e with ⟨⟨u, v⟩, huv⟩
  have hne : a s ≠ a (cyclicNext s) := a.injective.ne (cyclicNext_ne_self hk s).symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [tourStepEdge, mkEdgePair_of_lt' _ hlt, Subtype.ext_iff, Prod.ext_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2⟩, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2⟩
    · exfalso
      exact lt_asymm huv (h1 ▸ h2 ▸ hlt)
  · rw [tourStepEdge, mkEdgePair_of_gt' _ hgt, Subtype.ext_iff, Prod.ext_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exfalso
      exact lt_asymm huv (h1 ▸ h2 ▸ hgt)
    · exact ⟨h2, h1⟩

private lemma tourHasEdge_perm_iff_exists_tourStepEdge {k : ℕ} (hk : 2 ≤ k)
    (a : Equiv.Perm (Fin k)) (e : EdgePair k) :
    tourHasEdge (a : Fin k → Fin k) e ↔ ∃ s : Fin k, tourStepEdge hk a s = e := by
  rw [tourHasEdge_iff]
  exact exists_congr fun s ↦ (tourStepEdge_eq_iff hk a s e).symm

private lemma tourStepEdge_injective {k : ℕ} (hk : 3 ≤ k) (a : Equiv.Perm (Fin k)) :
    Function.Injective (tourStepEdge (by omega : 2 ≤ k) a) := by
  intro s₁ s₂ h
  have hstep := (tourStepEdge_eq_iff (by omega) a s₁ (tourStepEdge (by omega) a s₂)).mp h
  have hself := (tourStepEdge_eq_iff (by omega) a s₂ (tourStepEdge (by omega) a s₂)).mp rfl
  rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hself with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · exact a.injective (h1.trans g1.symm)
  · have hs₂ : s₂ = cyclicNext s₁ := a.injective (g1.trans h2.symm)
    have hs₁ : s₁ = cyclicNext s₂ := a.injective (h1.trans g2.symm)
    have hprev : cyclicPrev s₁ = cyclicNext s₁ := by
      rw [← hs₂, hs₁, cyclicPrev_cyclicNext]
    exact absurd hprev.symm (cyclicNext_ne_cyclicPrev hk s₁)
  · have hs₂ : s₂ = cyclicNext s₁ := a.injective (g1.trans h2.symm)
    have hs₁ : s₁ = cyclicNext s₂ := a.injective (h1.trans g2.symm)
    have hprev : cyclicPrev s₁ = cyclicNext s₁ := by
      rw [← hs₂, hs₁, cyclicPrev_cyclicNext]
    exact absurd hprev.symm (cyclicNext_ne_cyclicPrev hk s₁)
  · exact a.injective (h1.trans g1.symm)

private lemma tourStepEdge_cyclicPrev_eq_mkEdgePair {k : ℕ} (hk : 2 ≤ k)
    (a : Equiv.Perm (Fin k)) (r : Fin k) :
    tourStepEdge hk a (cyclicPrev r) =
      mkEdgePair (a.injective.ne (cyclicPrev_ne_self hk r)) :=
  mkEdgePair_congr _ _ rfl (congrArg a (cyclicNext_cyclicPrev r))

/-- For `k ≥ 3` and a Hamiltonian permutation `a : Equiv.Perm (Fin k)`, `alg1Row a r` contains
`liftEdge e` if and only if `a` contains `e` and the wrap-around edge connecting
`a (cyclicPrev r)` and `a r` is not `e`. -/
theorem tourHasEdge_alg1Row_liftEdge_iff {k : ℕ} (hk : 3 ≤ k)
    (a : Equiv.Perm (Fin k)) (r : Fin k) (e : EdgePair k) :
    tourHasEdge (alg1Row (a : Fin k → Fin k) r) (liftEdge e) ↔
      tourHasEdge (a : Fin k → Fin k) e ∧
        mkEdgePair (a.injective.ne (cyclicPrev_ne_self (by omega) r)) ≠ e := by
  have hk2 : 2 ≤ k := by omega
  rw [tourHasEdge_alg1Row_liftEdge_iff_exists,
    tourHasEdge_perm_iff_exists_tourStepEdge hk2 a e,
    ← tourStepEdge_cyclicPrev_eq_mkEdgePair hk2 a r]
  refine ⟨fun ⟨s, hs_ne, hs⟩ ↦ ?_, fun ⟨⟨s, hs⟩, hne⟩ ↦ ?_⟩
  · have hse : tourStepEdge hk2 a s = e := (tourStepEdge_eq_iff hk2 a s e).mpr hs
    refine ⟨⟨s, hse⟩, fun hprev ↦ hs_ne ?_⟩
    exact tourStepEdge_injective hk a (hse.trans hprev.symm)
  · refine ⟨s, fun heq ↦ hne (heq ▸ hs), ?_⟩
    exact (tourStepEdge_eq_iff hk2 a s e).mp hs

private lemma sum_edgeIndicator_mul_eq_card_filter {k : ℕ}
    (f : Fin k → (Fin (k + 1) → Fin (k + 1))) (e₁ e₂ : EdgePair (k + 1)) :
    (∑ r : Fin k, edgeIndicator (f r) e₁ * edgeIndicator (f r) e₂) =
      ((Finset.univ.filter (fun r : Fin k ↦
        tourHasEdge (f r) e₁ ∧ tourHasEdge (f r) e₂)).card : ℝ) := by
  have hmul : ∀ r : Fin k,
      edgeIndicator (f r) e₁ * edgeIndicator (f r) e₂ =
        if tourHasEdge (f r) e₁ ∧ tourHasEdge (f r) e₂ then 1 else 0 := by
    intro r
    rw [edgeIndicator_apply, edgeIndicator_apply]
    by_cases h1 : tourHasEdge (f r) e₁ <;> by_cases h2 : tourHasEdge (f r) e₂ <;> simp [h1, h2]
  simp_rw [hmul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Block sum identity (1): in every block $U_b$ generated by Algorithm 1 from a Hamiltonian tour
`a : Equiv.Perm (Fin k)` (`k ≥ 3`), each depot edge `depotEdge v` appears in exactly `2` rows. -/
theorem sum_alg1Row_depotEdge_self {k : ℕ} (hk : 3 ≤ k)
    (a : Equiv.Perm (Fin k)) (v : Fin k) :
    (∑ r : Fin k,
      edgeIndicator (alg1Row (a : Fin k → Fin k) r) (depotEdge v) *
        edgeIndicator (alg1Row (a : Fin k → Fin k) r) (depotEdge v)) = 2 := by
  rw [sum_edgeIndicator_mul_eq_card_filter]
  let r₁ : Fin k := a.symm v
  let r₂ : Fin k := cyclicNext (a.symm v)
  have hr₁_ne_r₂ : r₁ ≠ r₂ := (cyclicNext_ne_self (by omega) r₁).symm
  have hfilter :
      Finset.univ.filter (fun r : Fin k ↦
        tourHasEdge (alg1Row (a : Fin k → Fin k) r) (depotEdge v) ∧
          tourHasEdge (alg1Row (a : Fin k → Fin k) r) (depotEdge v)) = {r₁, r₂} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self,
      tourHasEdge_alg1Row_depotEdge_iff, Finset.mem_insert, Finset.mem_singleton, r₁, r₂]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with hr | hprev
      · exact Or.inl (a.injective (hr.trans (a.apply_symm_apply v).symm))
      · have hprev_eq : cyclicPrev r = a.symm v :=
          a.injective (hprev.trans (a.apply_symm_apply v).symm)
        exact Or.inr (by rw [← hprev_eq, cyclicNext_cyclicPrev])
    · rcases h with rfl | rfl
      · exact Or.inl (a.apply_symm_apply v)
      · exact Or.inr (by rw [cyclicPrev_cyclicNext, a.apply_symm_apply v])
  rw [hfilter, Finset.card_pair hr₁_ne_r₂]
  norm_num

/-- Block sum identity (2): for `u ≠ v`, `depotEdge u` and `depotEdge v` appear together in row `r`
of `alg1Row a` if and only if the wrap-around edge of rotation `r` is `(u, v)`, giving block sum
equal to `edgeIndicator a (mkEdgePair huv)`. -/
theorem sum_alg1Row_depotEdge_ne {k : ℕ} (hk : 3 ≤ k)
    (a : Equiv.Perm (Fin k)) {u v : Fin k} (huv : u ≠ v) :
    (∑ r : Fin k,
      edgeIndicator (alg1Row (a : Fin k → Fin k) r) (depotEdge u) *
        edgeIndicator (alg1Row (a : Fin k → Fin k) r) (depotEdge v)) =
      edgeIndicator (a : Fin k → Fin k) (mkEdgePair huv) := by
  have hk2 : 2 ≤ k := by omega
  rw [sum_edgeIndicator_mul_eq_card_filter]
  have hiff : ∀ r : Fin k,
      (tourHasEdge (alg1Row (a : Fin k → Fin k) r) (depotEdge u) ∧
        tourHasEdge (alg1Row (a : Fin k → Fin k) r) (depotEdge v)) ↔
        tourStepEdge hk2 a (cyclicPrev r) = mkEdgePair huv := by
    intro r
    rw [tourHasEdge_alg1Row_depotEdge_iff, tourHasEdge_alg1Row_depotEdge_iff,
      tourStepEdge_eq_iff hk2 a (cyclicPrev r) (mkEdgePair huv), cyclicNext_cyclicPrev]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [mkEdgePair_of_lt hlt]
      refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact absurd (hu.symm.trans hv) huv
        · exact Or.inr ⟨hv, hu⟩
        · exact Or.inl ⟨hu, hv⟩
        · exact absurd (hu.symm.trans hv) huv
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inr h1, Or.inl h2⟩
        · exact ⟨Or.inl h2, Or.inr h1⟩
    · rw [mkEdgePair_of_gt hgt]
      refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact absurd (hu.symm.trans hv) huv
        · exact Or.inl ⟨hv, hu⟩
        · exact Or.inr ⟨hu, hv⟩
        · exact absurd (hu.symm.trans hv) huv
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inl h2, Or.inr h1⟩
        · exact ⟨Or.inr h1, Or.inl h2⟩
  rw [edgeIndicator_apply]
  by_cases hhas : tourHasEdge (a : Fin k → Fin k) (mkEdgePair huv)
  · obtain ⟨s₀, hs₀⟩ := (tourHasEdge_perm_iff_exists_tourStepEdge hk2 a (mkEdgePair huv)).mp hhas
    have hfilter :
        Finset.univ.filter (fun r : Fin k ↦
          tourHasEdge (alg1Row (a : Fin k → Fin k) r) (depotEdge u) ∧
            tourHasEdge (alg1Row (a : Fin k → Fin k) r) (depotEdge v)) =
          {cyclicNext s₀} := by
      ext r
      rw [Finset.mem_filter, Finset.mem_singleton, hiff]
      simp only [Finset.mem_univ, true_and]
      refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
      · have heq : cyclicPrev r = s₀ := tourStepEdge_injective hk a (hr.trans hs₀.symm)
        rw [← heq, cyclicNext_cyclicPrev]
      · rw [hr, cyclicPrev_cyclicNext, hs₀]
    rw [hfilter]
    simp [hhas]
  · have hfilter :
        Finset.univ.filter (fun r : Fin k ↦
          tourHasEdge (alg1Row (a : Fin k → Fin k) r) (depotEdge u) ∧
            tourHasEdge (alg1Row (a : Fin k → Fin k) r) (depotEdge v)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hr
      exact hhas ((tourHasEdge_perm_iff_exists_tourStepEdge hk2 a (mkEdgePair huv)).mpr
        ⟨cyclicPrev r, (hiff r).mp hr⟩)
    rw [hfilter]
    simp [hhas]

/-- Block sum identity (3): in every block $U_b$ generated by Algorithm 1 from a Hamiltonian tour
`a : Equiv.Perm (Fin k)` (`k ≥ 3`), a lifted edge `liftEdge e` appears `k - 1` times if `e` is in
`a` and `0` times otherwise. -/
theorem sum_alg1Row_liftEdge_self {k : ℕ} (hk : 3 ≤ k)
    (a : Equiv.Perm (Fin k)) (e : EdgePair k) :
    (∑ r : Fin k,
      edgeIndicator (alg1Row (a : Fin k → Fin k) r) (liftEdge e) *
        edgeIndicator (alg1Row (a : Fin k → Fin k) r) (liftEdge e)) =
      ((k : ℝ) - 1) * edgeIndicator (a : Fin k → Fin k) e := by
  have hk2 : 2 ≤ k := by omega
  rw [sum_edgeIndicator_mul_eq_card_filter, edgeIndicator_apply]
  by_cases hhas : tourHasEdge (a : Fin k → Fin k) e
  · obtain ⟨s₀, hs₀⟩ := (tourHasEdge_perm_iff_exists_tourStepEdge hk2 a e).mp hhas
    have hfilter :
        Finset.univ.filter (fun r : Fin k ↦
          tourHasEdge (alg1Row (a : Fin k → Fin k) r) (liftEdge e) ∧
            tourHasEdge (alg1Row (a : Fin k → Fin k) r) (liftEdge e)) =
          Finset.univ.erase (cyclicNext s₀) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, and_self,
        tourHasEdge_alg1Row_liftEdge_iff hk, ← tourStepEdge_cyclicPrev_eq_mkEdgePair hk2 a r,
        hhas, Finset.mem_erase, ne_eq]
      refine ⟨fun hne hr ↦ hne ?_, fun hne hprev ↦ hne ?_⟩
      · rw [hr, cyclicPrev_cyclicNext, hs₀]
      · have heq : cyclicPrev r = s₀ := tourStepEdge_injective hk a (hprev.trans hs₀.symm)
        rw [← heq, cyclicNext_cyclicPrev]
    rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    simp [hhas]
  · have hfilter :
        Finset.univ.filter (fun r : Fin k ↦
          tourHasEdge (alg1Row (a : Fin k → Fin k) r) (liftEdge e) ∧
            tourHasEdge (alg1Row (a : Fin k → Fin k) r) (liftEdge e)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hr
      exact hhas ((tourHasEdge_alg1Row_liftEdge_iff hk a r e).mp hr.1).1
    rw [hfilter]
    simp [hhas]

/-- Block sum identity (4): for a depot edge `depotEdge w` and a lifted edge `liftEdge e`, their
co-occurrence count across the `k` rows of `alg1Row a` is `(if e.Inc w then 1 else 2)` when `e` is
in `a`, and `0` otherwise. -/
theorem sum_alg1Row_depotEdge_liftEdge {k : ℕ} (hk : 3 ≤ k)
    (a : Equiv.Perm (Fin k)) (w : Fin k) (e : EdgePair k) :
    (∑ r : Fin k,
      edgeIndicator (alg1Row (a : Fin k → Fin k) r) (depotEdge w) *
        edgeIndicator (alg1Row (a : Fin k → Fin k) r) (liftEdge e)) =
      (if e.Inc w then 1 else 2) * edgeIndicator (a : Fin k → Fin k) e := by
  have hk2 : 2 ≤ k := by omega
  rw [sum_edgeIndicator_mul_eq_card_filter, edgeIndicator_apply]
  by_cases hhas : tourHasEdge (a : Fin k → Fin k) e
  · obtain ⟨s₀, hs₀⟩ := (tourHasEdge_perm_iff_exists_tourStepEdge hk2 a e).mp hhas
    let r₁ : Fin k := a.symm w
    let r₂ : Fin k := cyclicNext (a.symm w)
    have hr₁_ne_r₂ : r₁ ≠ r₂ := (cyclicNext_ne_self hk2 r₁).symm
    have hfilter :
        Finset.univ.filter (fun r : Fin k ↦
          tourHasEdge (alg1Row (a : Fin k → Fin k) r) (depotEdge w) ∧
            tourHasEdge (alg1Row (a : Fin k → Fin k) r) (liftEdge e)) =
          ({r₁, r₂} : Finset (Fin k)).erase (cyclicNext s₀) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        tourHasEdge_alg1Row_depotEdge_iff, tourHasEdge_alg1Row_liftEdge_iff hk,
        ← tourStepEdge_cyclicPrev_eq_mkEdgePair hk2 a r, hhas, Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton, ne_eq, r₁, r₂]
      refine ⟨fun ⟨hw, hne⟩ ↦ ⟨?_, ?_⟩, fun ⟨hne, hw⟩ ↦ ⟨?_, ?_⟩⟩
      · intro hr
        exact hne (by rw [hr, cyclicPrev_cyclicNext, hs₀])
      · rcases hw with hw | hw
        · exact Or.inl (a.injective (hw.trans (a.apply_symm_apply w).symm))
        · have hprev : cyclicPrev r = a.symm w :=
            a.injective (hw.trans (a.apply_symm_apply w).symm)
          exact Or.inr (by rw [← hprev, cyclicNext_cyclicPrev])
      · rcases hw with rfl | rfl
        · exact Or.inl (a.apply_symm_apply w)
        · exact Or.inr (by rw [cyclicPrev_cyclicNext, a.apply_symm_apply w])
      · intro hprev
        have heq : cyclicPrev r = s₀ := tourStepEdge_injective hk a (hprev.trans hs₀.symm)
        exact hne (by rw [← heq, cyclicNext_cyclicPrev])
    have hmem_iff : cyclicNext s₀ ∈ ({r₁, r₂} : Finset (Fin k)) ↔ e.Inc w := by
      simp only [Finset.mem_insert, Finset.mem_singleton, r₁, r₂, cyclicNext_injective.eq_iff]
      rw [← hs₀, tourStepEdge, EdgePair.inc_mkEdgePair_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with h | h
        · exact Or.inr (by rw [h, a.apply_symm_apply])
        · exact Or.inl (by rw [h, a.apply_symm_apply])
      · rcases h with h | h
        · exact Or.inr (a.injective (by rw [a.apply_symm_apply, ← h]))
        · exact Or.inl (a.injective (by rw [a.apply_symm_apply, ← h]))
    rw [hfilter]
    by_cases hinc : e.Inc w
    · have hmem : cyclicNext s₀ ∈ ({r₁, r₂} : Finset (Fin k)) := hmem_iff.mpr hinc
      rw [Finset.card_erase_of_mem hmem, Finset.card_pair hr₁_ne_r₂]
      simp only [hhas, hinc, ↓reduceIte]
      norm_num
    · have hnotmem : cyclicNext s₀ ∉ ({r₁, r₂} : Finset (Fin k)) := fun hm ↦ hinc (hmem_iff.mp hm)
      rw [Finset.erase_eq_of_notMem hnotmem, Finset.card_pair hr₁_ne_r₂]
      simp only [hhas, hinc, ↓reduceIte]
      norm_num
  · have hfilter :
        Finset.univ.filter (fun r : Fin k ↦
          tourHasEdge (alg1Row (a : Fin k → Fin k) r) (depotEdge w) ∧
            tourHasEdge (alg1Row (a : Fin k → Fin k) r) (liftEdge e)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hr
      exact hhas ((tourHasEdge_alg1Row_liftEdge_iff hk a r e).mp hr.2).1
    rw [hfilter]
    simp [hhas]

/-- Block sum identity (5): for distinct edges `e₁ ≠ e₂` in `EdgePair k`, `liftEdge e₁` and
`liftEdge e₂` appear together in `k - 2` rows of `alg1Row a` if both `e₁` and `e₂` belong to `a`,
and in `0` rows otherwise. -/
theorem sum_alg1Row_liftEdge_ne {k : ℕ} (hk : 3 ≤ k)
    (a : Equiv.Perm (Fin k)) {e₁ e₂ : EdgePair k} (he : e₁ ≠ e₂) :
    (∑ r : Fin k,
      edgeIndicator (alg1Row (a : Fin k → Fin k) r) (liftEdge e₁) *
        edgeIndicator (alg1Row (a : Fin k → Fin k) r) (liftEdge e₂)) =
      ((k : ℝ) - 2) *
        (edgeIndicator (a : Fin k → Fin k) e₁ * edgeIndicator (a : Fin k → Fin k) e₂) := by
  have hk2 : 2 ≤ k := by omega
  rw [sum_edgeIndicator_mul_eq_card_filter, edgeIndicator_apply, edgeIndicator_apply]
  by_cases h1 : tourHasEdge (a : Fin k → Fin k) e₁
  · by_cases h2 : tourHasEdge (a : Fin k → Fin k) e₂
    · obtain ⟨s₁, hs₁⟩ := (tourHasEdge_perm_iff_exists_tourStepEdge hk2 a e₁).mp h1
      obtain ⟨s₂, hs₂⟩ := (tourHasEdge_perm_iff_exists_tourStepEdge hk2 a e₂).mp h2
      have hs_ne : cyclicNext s₁ ≠ cyclicNext s₂ := by
        intro h
        exact he
          (hs₁.symm.trans (congrArg (tourStepEdge hk2 a) (cyclicNext_injective h) |>.trans hs₂))
      have hfilter :
          Finset.univ.filter (fun r : Fin k ↦
            tourHasEdge (alg1Row (a : Fin k → Fin k) r) (liftEdge e₁) ∧
              tourHasEdge (alg1Row (a : Fin k → Fin k) r) (liftEdge e₂)) =
            (Finset.univ.erase (cyclicNext s₂)).erase (cyclicNext s₁) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true,
          tourHasEdge_alg1Row_liftEdge_iff hk, ← tourStepEdge_cyclicPrev_eq_mkEdgePair hk2 a r,
          h1, h2, Finset.mem_erase, ne_eq]
        refine ⟨fun ⟨hne1, hne2⟩ ↦ ⟨fun hr1 ↦ hne1 ?_, fun hr2 ↦ hne2 ?_⟩,
          fun ⟨hne1, hne2⟩ ↦ ⟨fun hp1 ↦ hne1 ?_, fun hp2 ↦ hne2 ?_⟩⟩
        · rw [hr1, cyclicPrev_cyclicNext, hs₁]
        · rw [hr2, cyclicPrev_cyclicNext, hs₂]
        · have heq : cyclicPrev r = s₁ := tourStepEdge_injective hk a (hp1.trans hs₁.symm)
          rw [← heq, cyclicNext_cyclicPrev]
        · have heq : cyclicPrev r = s₂ := tourStepEdge_injective hk a (hp2.trans hs₂.symm)
          rw [← heq, cyclicNext_cyclicPrev]
      have hmem1 : cyclicNext s₁ ∈ Finset.univ.erase (cyclicNext s₂) :=
        Finset.mem_erase.mpr ⟨hs_ne, Finset.mem_univ _⟩
      rw [hfilter, Finset.card_erase_of_mem hmem1,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp only [h1, h2, ↓reduceIte, mul_one]
      rw [Nat.sub_sub, Nat.cast_sub (by omega : 2 ≤ k)]
      norm_num
    · have hfilter :
          Finset.univ.filter (fun r : Fin k ↦
            tourHasEdge (alg1Row (a : Fin k → Fin k) r) (liftEdge e₁) ∧
              tourHasEdge (alg1Row (a : Fin k → Fin k) r) (liftEdge e₂)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _ hr
        exact h2 ((tourHasEdge_alg1Row_liftEdge_iff hk a r e₂).mp hr.2).1
      rw [hfilter]
      simp [h2]
  · have hfilter :
        Finset.univ.filter (fun r : Fin k ↦
          tourHasEdge (alg1Row (a : Fin k → Fin k) r) (liftEdge e₁) ∧
            tourHasEdge (alg1Row (a : Fin k → Fin k) r) (liftEdge e₂)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hr
      exact h1 ((tourHasEdge_alg1Row_liftEdge_iff hk a r e₁).mp hr.1).1
    rw [hfilter]
    simp [h1]

/-! ### 4. Theorem 3: Recursive Preservation of the Full-Design Moment Matrix and
$\phi$-Optimality -/

private lemma designMomentMatrix_alg1Design_apply {B k : ℕ}
    (D : Fin B → (Fin k → Fin k)) (e₁ e₂ : EdgePair (k + 1)) :
    designMomentMatrix (alg1Design D) e₁ e₂ =
      ((B : ℝ) * (k : ℝ))⁻¹ *
        ∑ b : Fin B, ∑ r : Fin k,
          edgeIndicator (alg1Row (D b) r) e₁ * edgeIndicator (alg1Row (D b) r) e₂ := by
  rw [designMomentMatrix_apply, Nat.cast_mul, ← finProdFinEquiv.sum_comp]
  simp [Fintype.sum_prod_type]

private lemma sum_edgeIndicator_of_momentMatrix_eq {B k : ℕ}
    (D : Fin B → (Fin k → Fin k))
    (hD : designMomentMatrix D = fullMomentFormula k) (e : EdgePair k) :
    (B : ℝ)⁻¹ * (∑ b : Fin B, edgeIndicator (D b) e) = 2 / ((k : ℝ) - 1) := by
  have hdiag : designMomentMatrix D e e = fullMomentFormula k e e := by rw [hD]
  rw [designMomentMatrix_apply] at hdiag
  simp_rw [edgeIndicator_mul_self] at hdiag
  rw [hdiag, fullMomentFormula_apply, edgeOverlapMatrix_self]
  simp

private lemma fullMomentFormula_succ_apply (k : ℕ) (e₁ e₂ : EdgePair (k + 1)) :
    fullMomentFormula (k + 1) e₁ e₂ =
      (2 / (k : ℝ)) * (if e₁ = e₂ then 1 else 0) +
        (2 / ((k : ℝ) * ((k : ℝ) - 1))) * edgeOverlapMatrix (k + 1) e₁ e₂ := by
  rw [fullMomentFormula_apply]
  push_cast
  ring_nf

/-- **Theorem 3** (`\label{thm:recursivedesign}`, L173–176 & Appendix L461–514): if `D` is a
`B`-row design of Hamiltonian circuits on `k ≥ 3` components whose normalized moment matrix matches
`fullMomentFormula k`, then the `(B * k)`-row design on `k + 1` components generated by
Algorithm 1 (`alg1Design`) has normalized moment matrix equal to `fullMomentFormula (k + 1)`. -/
theorem thm_recursivedesign {B k : ℕ} (hB : 0 < B) (hk : 3 ≤ k)
    (D : Fin B → Equiv.Perm (Fin k))
    (hD : designMomentMatrix (fun b ↦ (D b : Fin k → Fin k)) = fullMomentFormula k) :
    designMomentMatrix (alg1Design (fun b ↦ (D b : Fin k → Fin k))) =
      fullMomentFormula (k + 1) := by
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk2_ne : (k : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hentry : ∀ e₁ e₂ : EdgePair (k + 1),
      (∃ v : Fin k, e₁ = depotEdge v) ∨ (∃ d₁ : EdgePair k, e₁ = liftEdge d₁) →
      designMomentMatrix (alg1Design (fun b ↦ (D b : Fin k → Fin k))) e₁ e₂ =
        fullMomentFormula (k + 1) e₁ e₂ := by
    intro e₁ e₂ he₁
    rcases he₁ with ⟨u, rfl⟩ | ⟨d₁, rfl⟩
    · rcases edgePair_succ_eq_depotEdge_or_liftEdge e₂ with ⟨v, rfl⟩ | ⟨d₂, rfl⟩
      · by_cases huv : u = v
        · subst huv
          rw [designMomentMatrix_alg1Design_apply]
          simp_rw [sum_alg1Row_depotEdge_self hk (D _)]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            fullMomentFormula_succ_apply, edgeOverlapMatrix_self]
          simp only [↓reduceIte, mul_one, mul_zero, add_zero]
          field_simp
        · rw [designMomentMatrix_alg1Design_apply]
          simp_rw [sum_alg1Row_depotEdge_ne hk (D _) huv]
          have hsum := sum_edgeIndicator_of_momentMatrix_eq
            (fun b ↦ (D b : Fin k → Fin k)) hD (mkEdgePair huv)
          have hne : depotEdge u ≠ depotEdge v := depotEdge_inj.not.mpr huv
          rw [fullMomentFormula_succ_apply, edgeOverlapMatrix_depotEdge_depotEdge,
            mul_inv_rev, mul_assoc, hsum]
          simp only [hne, huv, ↓reduceIte, mul_zero, zero_add, mul_one]
          field_simp
      · rw [designMomentMatrix_alg1Design_apply]
        simp_rw [sum_alg1Row_depotEdge_liftEdge hk (D _) u d₂, ← Finset.mul_sum]
        have hsum := sum_edgeIndicator_of_momentMatrix_eq
          (fun b ↦ (D b : Fin k → Fin k)) hD d₂
        rw [fullMomentFormula_succ_apply, edgeOverlapMatrix_depotEdge_liftEdge, mul_inv_rev]
        simp only [depotEdge_ne_liftEdge u d₂, ↓reduceIte, mul_zero, zero_add]
        have hcalc :
            (k : ℝ)⁻¹ * (B : ℝ)⁻¹ * ((if d₂.Inc u then 1 else 2) *
              ∑ x : Fin B, edgeIndicator (D x : Fin k → Fin k) d₂) =
            (k : ℝ)⁻¹ * (if d₂.Inc u then 1 else 2) *
              ((B : ℝ)⁻¹ * ∑ x : Fin B, edgeIndicator (D x : Fin k → Fin k) d₂) := by
          ring
        rw [hcalc, hsum]
        field_simp
    · rcases edgePair_succ_eq_depotEdge_or_liftEdge e₂ with ⟨w, rfl⟩ | ⟨d₂, rfl⟩
      · rw [designMomentMatrix_alg1Design_apply]
        simp_rw [mul_comm (edgeIndicator _ (liftEdge d₁)),
          sum_alg1Row_depotEdge_liftEdge hk (D _) w d₁, ← Finset.mul_sum]
        have hsum := sum_edgeIndicator_of_momentMatrix_eq
          (fun b ↦ (D b : Fin k → Fin k)) hD d₁
        rw [fullMomentFormula_succ_apply, edgeOverlapMatrix_liftEdge_depotEdge, mul_inv_rev]
        simp only [(depotEdge_ne_liftEdge w d₁).symm, ↓reduceIte, mul_zero, zero_add]
        have hcalc :
            (k : ℝ)⁻¹ * (B : ℝ)⁻¹ * ((if d₁.Inc w then 1 else 2) *
              ∑ x : Fin B, edgeIndicator (D x : Fin k → Fin k) d₁) =
            (k : ℝ)⁻¹ * (if d₁.Inc w then 1 else 2) *
              ((B : ℝ)⁻¹ * ∑ x : Fin B, edgeIndicator (D x : Fin k → Fin k) d₁) := by
          ring
        rw [hcalc, hsum]
        field_simp
      · by_cases hd : d₁ = d₂
        · subst hd
          rw [designMomentMatrix_alg1Design_apply]
          simp_rw [sum_alg1Row_liftEdge_self hk (D _) d₁, ← Finset.mul_sum]
          have hsum := sum_edgeIndicator_of_momentMatrix_eq
            (fun b ↦ (D b : Fin k → Fin k)) hD d₁
          rw [fullMomentFormula_succ_apply, edgeOverlapMatrix_self, mul_inv_rev]
          simp only [↓reduceIte, mul_one, mul_zero, add_zero]
          have hcalc :
              (k : ℝ)⁻¹ * (B : ℝ)⁻¹ * (((k : ℝ) - 1) *
                ∑ x : Fin B, edgeIndicator (D x : Fin k → Fin k) d₁) =
              (k : ℝ)⁻¹ * ((k : ℝ) - 1) *
                ((B : ℝ)⁻¹ * ∑ x : Fin B, edgeIndicator (D x : Fin k → Fin k) d₁) := by
            ring
          rw [hcalc, hsum]
          field_simp
        · rw [designMomentMatrix_alg1Design_apply]
          simp_rw [sum_alg1Row_liftEdge_ne hk (D _) hd, ← Finset.mul_sum]
          have hentry_k :
              (B : ℝ)⁻¹ * (∑ b : Fin B,
                edgeIndicator (D b : Fin k → Fin k) d₁ *
                  edgeIndicator (D b : Fin k → Fin k) d₂) =
                fullMomentFormula k d₁ d₂ := by
            rw [← designMomentMatrix_apply (fun b ↦ (D b : Fin k → Fin k)), hD]
          rw [fullMomentFormula_succ_apply, edgeOverlapMatrix_liftEdge_liftEdge, mul_inv_rev]
          simp only [liftEdge_inj.not.mpr hd, ↓reduceIte, mul_zero, zero_add]
          have hcalc :
              (k : ℝ)⁻¹ * (B : ℝ)⁻¹ * (((k : ℝ) - 2) *
                ∑ x : Fin B, edgeIndicator (D x : Fin k → Fin k) d₁ *
                  edgeIndicator (D x : Fin k → Fin k) d₂) =
              (k : ℝ)⁻¹ * ((k : ℝ) - 2) *
                ((B : ℝ)⁻¹ * ∑ x : Fin B, edgeIndicator (D x : Fin k → Fin k) d₁ *
                  edgeIndicator (D x : Fin k → Fin k) d₂) := by
            ring
          rw [hcalc, hentry_k, fullMomentFormula_apply]
          simp only [hd, ↓reduceIte, mul_zero, zero_add]
          field_simp
  ext e₁ e₂
  exact hentry e₁ e₂ (edgePair_succ_eq_depotEdge_or_liftEdge e₁)

/-- **Theorem 3 ($\phi$-optimality form)** (`\label{thm:recursivedesign}`, L173–176): if `D` is a
`B`-row Hamiltonian circuit design on `k ≥ 3` components whose moment matrix matches
`fullMomentFormula k`, then the `(B * k)`-row design `alg1Design D` on `k + 1` components is
`ϕ`-optimal over all `n'`-run Hamiltonian circuit designs (`0 < n'`) for every concave,
edge-permutation-invariant optimality criterion `ϕ` on a conjugation-closed set `S`. -/
theorem thm_recursivedesign_phi_optimal {B k n' : ℕ} (hB : 0 < B) (hk : 3 ≤ k) (hn' : 0 < n')
    (D : Fin B → Equiv.Perm (Fin k))
    (hD : designMomentMatrix (fun b ↦ (D b : Fin k → Fin k)) = fullMomentFormula k)
    (S : Set (Matrix (EdgePair (k + 1)) (EdgePair (k + 1)) ℝ))
    (ϕ : Matrix (EdgePair (k + 1)) (EdgePair (k + 1)) ℝ → ℝ)
    (hconv : ConcaveOn ℝ S ϕ)
    (hinv : IsEdgePermInvariant ϕ)
    (hS : ∀ (π : Equiv.Perm (Fin (k + 1))) {M : Matrix (EdgePair (k + 1)) (EdgePair (k + 1)) ℝ},
      M ∈ S → (edgePermMatrix π)ᵀ * M * edgePermMatrix π ∈ S)
    (D' : Fin n' → Equiv.Perm (Fin (k + 1)))
    (hD' : designMomentMatrix (fun i ↦ (D' i : Fin (k + 1) → Fin (k + 1))) ∈ S) :
    ϕ (designMomentMatrix (fun i ↦ (D' i : Fin (k + 1) → Fin (k + 1)))) ≤
      ϕ (designMomentMatrix (alg1Design (fun b ↦ (D b : Fin k → Fin k)))) := by
  rw [thm_recursivedesign hB hk D hD, ← thm_fullmomentmat (by omega : 3 ≤ k + 1)]
  exact cor_fulloptimal hn' S ϕ hconv hinv hS D' hD'

/-- **Theorem 3 (from strict-concavity $\phi$-optimality of $D_{m-1}$)**
(`\label{thm:recursivedesign}`, L173–176): if `D` is `ϕ₀`-optimal on `k ≥ 3` components for any
strictly concave, edge-permutation-invariant criterion `ϕ₀` on a conjugation-closed set `S₀`, then
`alg1Design D` achieves moment matrix `fullMomentFormula (k + 1)` and is `ψ`-optimal on `k + 1`
components for every concave, edge-permutation-invariant criterion `ψ`. -/
theorem thm_recursivedesign_of_strictConcave_optimal {B k n' : ℕ} (hB : 0 < B) (hk : 3 ≤ k)
    (hn' : 0 < n')
    (S₀ : Set (Matrix (EdgePair k) (EdgePair k) ℝ))
    (ϕ₀ : Matrix (EdgePair k) (EdgePair k) ℝ → ℝ)
    (hconv₀ : StrictConcaveOn ℝ S₀ ϕ₀)
    (hinv₀ : IsEdgePermInvariant ϕ₀)
    (hS₀ : ∀ (π : Equiv.Perm (Fin k)) {M : Matrix (EdgePair k) (EdgePair k) ℝ},
      M ∈ S₀ → (edgePermMatrix π)ᵀ * M * edgePermMatrix π ∈ S₀)
    (D : Fin B → Equiv.Perm (Fin k))
    (hD_mem : designMomentMatrix (fun b ↦ (D b : Fin k → Fin k)) ∈ S₀)
    (hD_opt : ϕ₀ (fullDesignMomentMatrix k) ≤
      ϕ₀ (designMomentMatrix (fun b ↦ (D b : Fin k → Fin k))))
    (S : Set (Matrix (EdgePair (k + 1)) (EdgePair (k + 1)) ℝ))
    (ψ : Matrix (EdgePair (k + 1)) (EdgePair (k + 1)) ℝ → ℝ)
    (hconv : ConcaveOn ℝ S ψ)
    (hinv : IsEdgePermInvariant ψ)
    (hS : ∀ (π : Equiv.Perm (Fin (k + 1))) {M : Matrix (EdgePair (k + 1)) (EdgePair (k + 1)) ℝ},
      M ∈ S → (edgePermMatrix π)ᵀ * M * edgePermMatrix π ∈ S)
    (D' : Fin n' → Equiv.Perm (Fin (k + 1)))
    (hD' : designMomentMatrix (fun i ↦ (D' i : Fin (k + 1) → Fin (k + 1))) ∈ S) :
    ψ (designMomentMatrix (fun i ↦ (D' i : Fin (k + 1) → Fin (k + 1)))) ≤
      ψ (designMomentMatrix (alg1Design (fun b ↦ (D b : Fin k → Fin k)))) := by
  have hM : designMomentMatrix (fun b ↦ (D b : Fin k → Fin k)) = fullMomentFormula k := by
    rw [← thm_fullmomentmat hk]
    exact eq_fullDesignMomentMatrix_of_strictConcave_optimal hB S₀ ϕ₀ hconv₀ hinv₀ hS₀ D
      hD_mem hD_opt
  exact thm_recursivedesign_phi_optimal hB hk hn' D hM S ψ hconv hinv hS D' hD'

/-- **Theorem 3 (Bayesian $D$-optimality preservation)** (`\label{thm:recursivedesign}`, L171–176):
if a `B`-row Hamiltonian circuit design `D` on `k ≥ 3` components is Bayesian $D$-optimal under an
isotropic prior precision $R_k = c_0 I$ (`0 < c_0`), then `alg1Design D` is Bayesian $D$-optimal on
`k + 1` components under every isotropic prior precision $R_{k+1} = c I$ (`0 < c`). -/
theorem thm_recursivedesign_of_bayesD_optimal {B k n' : ℕ} (hB : 0 < B) (hk : 3 ≤ k)
    (hn' : 0 < n') {c₀ c : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c)
    (D : Fin B → Equiv.Perm (Fin k))
    (hD_opt : momentBayesDCriterion (c₀ • 1) (fullDesignMomentMatrix k) ≤
      momentBayesDCriterion (c₀ • 1) (designMomentMatrix (fun b ↦ (D b : Fin k → Fin k))))
    (D' : Fin n' → Equiv.Perm (Fin (k + 1))) :
    momentBayesDCriterion (c • 1)
        (designMomentMatrix (fun i ↦ (D' i : Fin (k + 1) → Fin (k + 1)))) ≤
      momentBayesDCriterion (c • 1)
        (designMomentMatrix (alg1Design (fun b ↦ (D b : Fin k → Fin k)))) := by
  have hM : designMomentMatrix (fun b ↦ (D b : Fin k → Fin k)) = fullMomentFormula k := by
    rw [← thm_fullmomentmat hk]
    exact eq_fullDesignMomentMatrix_of_bayesD_optimal hB hc₀ D hD_opt
  rw [thm_recursivedesign hB hk D hM, ← thm_fullmomentmat (by omega : 3 ≤ k + 1)]
  exact cor_fulloptimal_bayesD hn' hc D'

/-- The recursively constructed design `alg1Design D` achieves relative Bayesian $D$-efficiency
equal to `1` relative to `fullMomentFormula (k + 1)`. -/
theorem thm_recursivedesign_relativeDEfficiency_eq_one {B k : ℕ} (hB : 0 < B) (hk : 3 ≤ k)
    (D : Fin B → Equiv.Perm (Fin k))
    (hD : designMomentMatrix (fun b ↦ (D b : Fin k → Fin k)) = fullMomentFormula k)
    (R : Matrix (EdgePair (k + 1)) (EdgePair (k + 1)) ℝ)
    (hdet : (fullMomentFormula (k + 1) + R).det ≠ 0) :
    relativeDEfficiency R (fullMomentFormula (k + 1))
      (alg1Design (fun b ↦ (D b : Fin k → Fin k))) = 1 := by
  refine relativeDEfficiency_self_eq_one R (fullMomentFormula (k + 1)) _ ?_ hdet
  rw [thm_recursivedesign hB hk D hD]

/-! ### 5. Table 1: Optimal Half-Fractional Design for $m = 5$ Components -/

/-- The 6-row $\phi$-optimal half-fractional design in $m = 5$ components from Table 1
(`\label{tab:m5opt}`, L180–194), written in 0-indexed vertex labels on `Fin 5` corresponding to the
1-indexed rows `(1,2,4,3,5)`, `(1,2,3,5,4)`, `(1,2,5,4,3)`, `(1,5,2,3,4)`, `(1,3,2,4,5)`, and
`(1,3,5,2,4)`. -/
def table1DesignM5 : Fin 6 → (Fin 5 → Fin 5)
  | 0 => ![0, 1, 3, 2, 4]
  | 1 => ![0, 1, 2, 4, 3]
  | 2 => ![0, 1, 4, 3, 2]
  | 3 => ![0, 4, 1, 2, 3]
  | 4 => ![0, 2, 1, 3, 4]
  | 5 => ![0, 2, 4, 1, 3]

/-- Every row of `table1DesignM5` is a Hamiltonian tour on `Fin 5`. -/
theorem table1DesignM5_isHamiltonianTour (b : Fin 6) :
    IsHamiltonianTour (table1DesignM5 b) := by
  rw [isHamiltonianTour_iff, Function.Bijective]
  revert b
  decide

/-- Permutation bundling of `table1DesignM5`. -/
noncomputable def table1PermM5 (b : Fin 6) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (table1DesignM5 b)
    ((isHamiltonianTour_iff _).mp (table1DesignM5_isHamiltonianTour b))

@[simp]
theorem coe_table1PermM5 (b : Fin 6) :
    (table1PermM5 b : Fin 5 → Fin 5) = table1DesignM5 b := by
  rfl

private lemma table1DesignM5_cooccurrence_card (e₁ e₂ : EdgePair 5) :
    (Finset.univ.filter (fun b : Fin 6 ↦
      tourHasEdge (table1DesignM5 b) e₁ ∧ tourHasEdge (table1DesignM5 b) e₂)).card =
      if e₁ = e₂ then 3 else if e₁.Disjoint e₂ then 2 else 1 := by
  simp only [tourHasEdge_iff, EdgePair.disjoint_iff, cyclicNext_def]
  revert e₁ e₂
  decide

/-- The 6-row half-fractional design `table1DesignM5` from Table 1 has
normalized moment matrix equal to `fullMomentFormula 5`. -/
theorem table1DesignM5_momentMatrix :
    designMomentMatrix table1DesignM5 = fullMomentFormula 5 := by
  ext e₁ e₂
  rw [designMomentMatrix_apply, fullMomentFormula_apply, edgeOverlapMatrix_apply]
  have hmul : ∀ b : Fin 6,
      edgeIndicator (table1DesignM5 b) e₁ * edgeIndicator (table1DesignM5 b) e₂ =
        if tourHasEdge (table1DesignM5 b) e₁ ∧ tourHasEdge (table1DesignM5 b) e₂ then 1 else 0 := by
    intro b
    rw [edgeIndicator_apply, edgeIndicator_apply]
    by_cases h1 : tourHasEdge (table1DesignM5 b) e₁ <;>
      by_cases h2 : tourHasEdge (table1DesignM5 b) e₂ <;> simp [h1, h2]
  simp_rw [hmul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    table1DesignM5_cooccurrence_card]
  by_cases he : e₁ = e₂
  · simp [he]
    norm_num
  · by_cases hd : e₁.Disjoint e₂ <;> simp [he, hd] <;> norm_num

/-- The 6-row design `table1DesignM5` from Table 1 is `ϕ`-optimal for every
concave, edge-permutation-invariant criterion `ϕ` on `5` components. -/
theorem table1DesignM5_phi_optimal {n' : ℕ} (hn' : 0 < n')
    (S : Set (Matrix (EdgePair 5) (EdgePair 5) ℝ))
    (ϕ : Matrix (EdgePair 5) (EdgePair 5) ℝ → ℝ)
    (hconv : ConcaveOn ℝ S ϕ)
    (hinv : IsEdgePermInvariant ϕ)
    (hS : ∀ (π : Equiv.Perm (Fin 5)) {M : Matrix (EdgePair 5) (EdgePair 5) ℝ},
      M ∈ S → (edgePermMatrix π)ᵀ * M * edgePermMatrix π ∈ S)
    (D' : Fin n' → Equiv.Perm (Fin 5))
    (hD' : designMomentMatrix (fun i ↦ (D' i : Fin 5 → Fin 5)) ∈ S) :
    ϕ (designMomentMatrix (fun i ↦ (D' i : Fin 5 → Fin 5))) ≤
      ϕ (designMomentMatrix table1DesignM5) := by
  rw [table1DesignM5_momentMatrix, ← thm_fullmomentmat (by decide : 3 ≤ 5)]
  exact cor_fulloptimal hn' S ϕ hconv hinv hS D' hD'

/-- The 6-row design `table1DesignM5` from Table 1 is Bayesian $D$-optimal
under every isotropic prior precision $R = c I$ (`0 < c`). -/
theorem table1DesignM5_bayesD_optimal {n' : ℕ} (hn' : 0 < n') {c : ℝ} (hc : 0 < c)
    (D' : Fin n' → Equiv.Perm (Fin 5)) :
    momentBayesDCriterion (c • 1) (designMomentMatrix (fun i ↦ (D' i : Fin 5 → Fin 5))) ≤
      momentBayesDCriterion (c • 1) (designMomentMatrix table1DesignM5) := by
  rw [table1DesignM5_momentMatrix, ← thm_fullmomentmat (by decide : 3 ≤ 5)]
  exact cor_fulloptimal_bayesD hn' hc D'

/-- **Theorem 3 (unnormalized Eq. (4) Bayesian $D$-optimality)**: for `B > 0`, `k ≥ 3`, and
isotropic prior precision $R = c I$ (`0 < c`), if `D` has moment matrix `fullMomentFormula k`, then
`alg1Design D` maximizes the unnormalized Eq. (4) criterion `bayesDOptimality (c • 1)` over all
`(B * k)`-run Hamiltonian circuit designs on `k + 1` components. -/
theorem thm_recursivedesign_bayesDOptimality_optimal {B k : ℕ} (hB : 0 < B) (hk : 3 ≤ k)
    {c : ℝ} (hc : 0 < c)
    (D : Fin B → Equiv.Perm (Fin k))
    (hD : designMomentMatrix (fun b ↦ (D b : Fin k → Fin k)) = fullMomentFormula k)
    (D' : Fin (B * k) → Equiv.Perm (Fin (k + 1))) :
    bayesDOptimality (c • 1) (fun i ↦ (D' i : Fin (k + 1) → Fin (k + 1))) ≤
      bayesDOptimality (c • 1) (alg1Design (fun b ↦ (D b : Fin k → Fin k))) := by
  refine cor_fulloptimal_bayesDOptimality (Nat.mul_pos hB (by omega)) hc _ ?_ D'
  rw [thm_recursivedesign hB hk D hD, ← thm_fullmomentmat (by omega : 3 ≤ k + 1)]

/-- The 6-row design `table1DesignM5` from Table 1 maximizes the unnormalized
Eq. (4) Bayesian $D$-optimality criterion `bayesDOptimality (c • 1)` over all 6-run Hamiltonian
circuit designs on `5` components for every isotropic prior precision $R = c I$ (`0 < c`). -/
theorem table1DesignM5_bayesDOptimality_optimal {c : ℝ} (hc : 0 < c)
    (D' : Fin 6 → Equiv.Perm (Fin 5)) :
    bayesDOptimality (c • 1) (fun i ↦ (D' i : Fin 5 → Fin 5)) ≤
      bayesDOptimality (c • 1) table1DesignM5 := by
  refine cor_fulloptimal_bayesDOptimality (by decide : 0 < 6) hc _ ?_ D'
  rw [table1DesignM5_momentMatrix, ← thm_fullmomentmat (by decide : 3 ≤ 5)]

end Papers.arxiv_2410_17392
