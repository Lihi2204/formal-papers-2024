module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v2), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.FoldedBoundary

/-!
# Folded Space-Time Tensor-Contraction Duality (`eq:TtoB`)

Proves the exact folded space-time duality identities equating matrix elements of the `n`-step
cell space-transfer operator `cellSpaceTransfer` between `|1\rangle` and
`|\Pi_{2t}^{2\tau\dagger}\rangle` with `2^{2t} \mathrm{tr}(\mathcal{B}_{n,\tau}^t)` for both
`\tau = 0` and `\tau > 0` in `arXiv:2402.19096v2` (*"Structural Stability Hypothesis of Dual
Unitary Quantum Chaos"*).

## Main declarations
- `cellSpaceTransfer_eq_foldedTransferBZero`: exact identity
  `\langle 1 | T^n | 1 \rangle = 2^{2t} \mathrm{tr}(\mathcal{B}_{n, 0}^t)` (Eq. `eq:TtoB`).
- `cellSpaceTransfer_eq_foldedTransferBTau`: exact identity
  `\langle 1 | T^n | \Pi_{2t}^{2\tau\dagger} \rangle = 2^{2t} \mathrm{tr}(\mathcal{B}_{n, \tau}^t)`
  (Sec. 5).

## Source correspondence
- `arxiv_2.tex` (`arXiv:2402.19096v2`), Sec. 5
  (`sec:discussion`, Eq. `eq:TtoB`).
-/

public section

namespace Papers.arxiv_2402_19096

open Matrix Complex
open scoped Kronecker

private def forwardChain (n t : ℕ) [NeZero t]
    (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
  (List.ofFn fun c : Fin n ↦ cellForward (V c) (W c) t).prod

private lemma forwardChain_succ (m t : ℕ) [NeZero t]
    (V W : Fin (m + 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    forwardChain (m + 1) t V W =
      cellForward (V 0) (W 0) t * forwardChain m t (fun c ↦ V c.succ) (fun c ↦ W c.succ) := by
  simp [forwardChain, List.ofFn_succ, List.prod_cons]

private lemma list_prod_cellSpaceTransfer (n t : ℕ) [NeZero t]
    (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (List.ofFn fun c : Fin n ↦ cellSpaceTransfer (V c) (W c) t).prod =
      forwardChain n t V W ⊗ₖ conjMat (forwardChain n t V W) := by
  induction n with
  | zero => simp [forwardChain]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun c ↦ V c.succ) (fun c ↦ W c.succ),
      cellSpaceTransfer_def, ← Matrix.mul_kronecker_mul, ← conjMat_mul, ← forwardChain_succ]

private def evIdx (t : ℕ) (k : Fin t) : Fin (2 * t) := ⟨2 * k.1, by omega⟩

private def odIdx (t : ℕ) (k : Fin t) : Fin (2 * t) := ⟨2 * k.1 + 1, by omega⟩

private lemma finShift_two_mul_evIdx (t : ℕ) [NeZero t] (k : Fin t) (τ : ℕ) :
    finShift (2 * t) (evIdx t k) (2 * τ) = evIdx t (finShift t k τ) := by
  ext
  simp only [finShift_val, evIdx]
  rw [show 2 * k.1 + 2 * τ = 2 * (k.1 + τ) by ring, Nat.mul_mod_mul_left]

private lemma finShift_two_mul_odIdx (t : ℕ) [NeZero t] (k : Fin t) (τ : ℕ) :
    finShift (2 * t) (odIdx t k) (2 * τ) = odIdx t (finShift t k τ) := by
  ext
  simp only [finShift_val, odIdx]
  have hd := Nat.mod_add_div (k.1 + τ) t
  have hlt : 2 * ((k.1 + τ) % t) + 1 < 2 * t := by
    have := Nat.mod_lt (k.1 + τ) (NeZero.pos t)
    omega
  have heq : 2 * k.1 + 1 + 2 * τ = 2 * ((k.1 + τ) % t) + 1 + ((k.1 + τ) / t) * (2 * t) := by
    linarith
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private lemma finShift_one_add (t : ℕ) [NeZero t] (k : Fin t) (m : ℕ) :
    finShift t (k + 1) m = finShift t k (m + 1) := by
  rw [← finShift_one, finShift_add, add_comm 1 m]

private lemma finShift_add_one (t : ℕ) [NeZero t] (k : Fin t) (m : ℕ) :
    finShift t (k + 1) m = finShift t k m + 1 := by
  rw [finShift_one_add, ← finShift_add, finShift_one]

private lemma finShift_sub_one (t : ℕ) [NeZero t] (k : Fin t) (m : ℕ) :
    finShift t (k - 1) m = finShift t k m - 1 := by
  have h := finShift_add_one t (k - 1) m
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma finShift_one_evIdx (t : ℕ) [NeZero t] (k : Fin t) :
    finShift (2 * t) (evIdx t k) 1 = odIdx t k := by
  ext
  simp only [finShift_val, evIdx, odIdx]
  rw [Nat.mod_eq_of_lt (by omega)]

private lemma finShift_one_odIdx (t : ℕ) [NeZero t] (a : Fin t) :
    finShift (2 * t) (odIdx t a) 1 = evIdx t (a + 1) := by
  ext
  simp only [finShift_val, odIdx, evIdx, Fin.val_add]
  rw [Fin.val_one' t]
  by_cases ha : a.1 + 1 < t
  · rw [Nat.mod_eq_of_lt (by omega : 1 < t), Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (by omega : 2 * a.1 + 1 + 1 < 2 * t)]
    ring
  · have haeq : a.1 + 1 = t := by have := a.2; omega
    rw [Nat.add_mod_mod, haeq, Nat.mod_self, mul_zero]
    rw [show 2 * a.1 + 1 + 1 = 2 * t by omega, Nat.mod_self]

private lemma finShift_one_odIdx_sub (t : ℕ) [NeZero t] (k : Fin t) :
    finShift (2 * t) (odIdx t (k - 1)) 1 = evIdx t k := by
  simpa [sub_add_cancel] using finShift_one_odIdx t (k - 1)

private def timePairEquiv (t : ℕ) :
    (Fin (2 * t) → Fin 2) ≃ (Fin t → Fin 2) × (Fin t → Fin 2) where
  toFun σ := (fun k ↦ σ (evIdx t k), fun k ↦ σ (odIdx t k))
  invFun p i := if i.1 % 2 = 0 then p.1 ⟨i.1 / 2, by omega⟩ else p.2 ⟨i.1 / 2, by omega⟩
  left_inv σ := by
    ext1 ⟨i, hi⟩
    by_cases hm : i % 2 = 0
    · simp only [hm, ↓reduceIte]; congr 1; ext; dsimp [evIdx]; omega
    · simp only [hm, ↓reduceIte]; congr 1; ext; dsimp [odIdx]; omega
  right_inv p := by
    ext k
    · simp [evIdx]
    · have hd : (2 * k.1 + 1) / 2 = k.1 := by omega
      simp [odIdx, hd]

private lemma timePairEquiv_symm_evIdx (t : ℕ) (e o : Fin t → Fin 2) (k : Fin t) :
    (timePairEquiv t).symm (e, o) (evIdx t k) = e k := by
  simp [timePairEquiv, evIdx]

private lemma timePairEquiv_symm_odIdx (t : ℕ) (e o : Fin t → Fin 2) (k : Fin t) :
    (timePairEquiv t).symm (e, o) (odIdx t k) = o k := by
  have hd : (2 * k.1 + 1) / 2 = k.1 := by omega
  simp [timePairEquiv, odIdx, hd]

private lemma cellForward_apply_timePair (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (t : ℕ) [NeZero t] (α β : Fin (2 * t) → Fin 2) :
    cellForward V W t α β =
      ∑ e : Fin t → Fin 2, ∑ o : Fin t → Fin 2,
        ∏ k : Fin t,
          V (α (odIdx t k), o k) (α (evIdx t k), e k) *
            W (e k, β (evIdx t k)) (o (k - 1), β (odIdx t (k - 1))) := by
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hcf : cellForward V W t =
      evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V) *
        (siteShift (2 * t) * evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W) *
          (siteShift (2 * t))ᴴ) := by
    simp only [cellForward_def, Matrix.mul_assoc]
  rw [hcf, Matrix.mul_apply]
  have hS_mul (u γ : Fin (2 * t) → Fin 2) :
      (siteShift (2 * t) * evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W)) u γ =
        evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W) (fun i ↦ u (i - 1)) γ := by
    rw [Matrix.mul_apply]
    have heq (x : Fin (2 * t) → Fin 2) :
        (u = fun i ↦ x (i + 1)) ↔ x = (fun i ↦ u (i - 1)) :=
      ⟨fun h ↦ funext fun i ↦ by rw [h]; simp [sub_add_cancel],
       fun h ↦ funext fun i ↦ by rw [h]; simp [add_sub_cancel_right]⟩
    simp only [siteShift_apply, heq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hSW (u : Fin (2 * t) → Fin 2) :
      (siteShift (2 * t) * evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W) *
          (siteShift (2 * t))ᴴ) u β =
        ∏ k : Fin t, W (u (evIdx t k), β (evIdx t k))
          (u (odIdx t (k - 1)), β (odIdx t (k - 1))) := by
    rw [Matrix.mul_apply]
    simp_rw [hS_mul, siteShift_conjTranspose_apply]
    have heq (γ : Fin (2 * t) → Fin 2) :
        (β = fun i ↦ γ (i + 1)) ↔ γ = (fun i ↦ β (i - 1)) :=
      ⟨fun h ↦ funext fun i ↦ by rw [h]; simp [sub_add_cancel],
       fun h ↦ funext fun i ↦ by rw [h]; simp [add_sub_cancel_right]⟩
    simp only [heq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      evenBrickLayer_apply]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [pairEquiv_apply, pairEquiv_apply, reshuffleGate_apply]
    have h1 : (⟨2 * k.1, by omega⟩ : Fin (2 * t)) - 1 = odIdx t (k - 1) := by
      have h0 := finShift_one_odIdx_sub t k
      rw [finShift_one] at h0; exact (eq_sub_of_add_eq h0).symm
    have h2 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * t)) - 1 = evIdx t k := by
      have h0 := finShift_one_evIdx t k
      rw [finShift_one] at h0; exact (eq_sub_of_add_eq h0).symm
    rw [h1, h2]
  simp_rw [hSW, evenBrickLayer_apply, pairEquiv_apply, reshuffleGate_apply]
  rw [Fintype.sum_equiv (timePairEquiv t) _
    (fun p ↦ (∏ k : Fin t, V (α (odIdx t k), p.2 k) (α (evIdx t k), p.1 k)) *
      ∏ k : Fin t, W (p.1 k, β (evIdx t k)) (p.2 (k - 1), β (odIdx t (k - 1)))) fun u ↦ by
      simp [timePairEquiv, evIdx, odIdx]]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.prod_mul_distrib]

private lemma forwardChain_apply_grid (m t : ℕ) [NeZero t]
    (V W : Fin (m + 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (α β : Fin (2 * t) → Fin 2) :
    forwardChain (m + 1) t V W α β =
      ∑ e : Fin (2 * m + 1) → Fin t → Fin 2,
      ∑ o : Fin (2 * m + 1) → Fin t → Fin 2,
        (∏ k : Fin t,
          V 0 (α (odIdx t k), o ⟨0, by omega⟩ k) (α (evIdx t k), e ⟨0, by omega⟩ k)) *
        (∏ c : Fin m, ∏ k : Fin t,
          W ⟨c.1, by omega⟩
            (e ⟨2 * c.1, by omega⟩ k, e ⟨2 * c.1 + 1, by omega⟩ k)
            (o ⟨2 * c.1, by omega⟩ (k - 1), o ⟨2 * c.1 + 1, by omega⟩ (k - 1))) *
        (∏ c : Fin m, ∏ k : Fin t,
          V ⟨c.1 + 1, by omega⟩
            (o ⟨2 * c.1 + 1, by omega⟩ k, o ⟨2 * c.1 + 2, by omega⟩ k)
            (e ⟨2 * c.1 + 1, by omega⟩ k, e ⟨2 * c.1 + 2, by omega⟩ k)) *
        (∏ k : Fin t,
          W ⟨m, by omega⟩
            (e ⟨2 * m, by omega⟩ k, β (evIdx t k))
            (o ⟨2 * m, by omega⟩ (k - 1), β (odIdx t (k - 1)))) := by
  induction m generalizing α with
  | zero =>
    rw [forwardChain, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      cellForward_apply_timePair]
    let eqv : (Fin (2 * 0 + 1) → Fin t → Fin 2) ≃ (Fin t → Fin 2) :=
      { toFun := fun f ↦ f ⟨0, by omega⟩
        invFun := fun f _ ↦ f
        left_inv := fun f ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    symm
    rw [← Equiv.sum_comp eqv.symm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Equiv.sum_comp eqv.symm]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    simp [Finset.prod_mul_distrib, eqv]
  | succ m ih =>
    rw [forwardChain_succ, Matrix.mul_apply]
    simp_rw [cellForward_apply_timePair, ih]
    let splitE : (Fin (2 * (m + 1) + 1) → Fin t → Fin 2) ≃
        ((Fin t → Fin 2) × (Fin t → Fin 2)) × (Fin (2 * m + 1) → Fin t → Fin 2) :=
      { toFun := fun e ↦ ((e ⟨0, by omega⟩, e ⟨1, by omega⟩), fun i ↦ e ⟨i.1 + 2, by omega⟩)
        invFun := fun p i ↦
          if i.1 = 0 then p.1.1 else if i.1 = 1 then p.1.2 else p.2 ⟨i.1 - 2, by omega⟩
        left_inv := fun e ↦ by
          ext1 ⟨i, hi⟩
          by_cases h0 : i = 0
          · subst h0; rfl
          · by_cases h1 : i = 1
            · subst h1; rfl
            · dsimp only
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
                ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
              congr 1; ext; dsimp; omega
        right_inv := fun ⟨⟨a, b⟩, r⟩ ↦ by ext i <;> simp }
    symm
    rw [← Equiv.sum_comp splitE.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs =>
      enter [2, a, 2, b, 2, eR]
      rw [← Equiv.sum_comp splitE.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp (timePairEquiv t).symm, Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_rhs => enter [2, γ0]; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    conv_rhs => enter [2, γ1]; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => enter [2, eR]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun eR _ ↦ Finset.sum_congr rfl fun a' _ ↦
      Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun oR _ ↦ ?_
    simp_rw [timePairEquiv_symm_evIdx, timePairEquiv_symm_odIdx]
    have hs0 (x y : Fin t → Fin 2) (r : Fin (2 * m + 1) → Fin t → Fin 2) :
        splitE.symm ((x, y), r) ⟨0, by omega⟩ = x := rfl
    have hs1 (x y : Fin t → Fin 2) (r : Fin (2 * m + 1) → Fin t → Fin 2) :
        splitE.symm ((x, y), r) ⟨1, by omega⟩ = y := rfl
    have hs_ge (x y : Fin t → Fin 2) (r : Fin (2 * m + 1) → Fin t → Fin 2)
        (j : ℕ) (hj : 2 ≤ j) (hj' : j < 2 * (m + 1) + 1) :
        splitE.symm ((x, y), r) ⟨j, hj'⟩ = r ⟨j - 2, by omega⟩ := by
      have h1 : j ≠ 1 := by omega
      simp [splitE, show j ≠ 0 by omega, h1]
    have hw_ev (x y : Fin t → Fin 2) (r : Fin (2 * m + 1) → Fin t → Fin 2) (i : Fin m) :
        splitE.symm ((x, y), r) ⟨2 * (i.1 + 1), by omega⟩ = r ⟨2 * i.1, by omega⟩ := by
      rw [hs_ge _ _ _ _ (by omega)]; exact congrArg r (Fin.ext (by dsimp; omega))
    have hw_od (x y : Fin t → Fin 2) (r : Fin (2 * m + 1) → Fin t → Fin 2) (i : Fin m) :
        splitE.symm ((x, y), r) ⟨2 * (i.1 + 1) + 1, by omega⟩ = r ⟨2 * i.1 + 1, by omega⟩ := by
      rw [hs_ge _ _ _ _ (by omega)]; exact congrArg r (Fin.ext (by dsimp; omega))
    have hv_ev (x y : Fin t → Fin 2) (r : Fin (2 * m + 1) → Fin t → Fin 2) (i : Fin m) :
        splitE.symm ((x, y), r) ⟨2 * (i.1 + 1) + 2, by omega⟩ = r ⟨2 * i.1 + 2, by omega⟩ := by
      rw [hs_ge _ _ _ _ (by omega)]; exact congrArg r (Fin.ext (by dsimp; omega))
    have hv_02 (x y : Fin t → Fin 2) (r : Fin (2 * m + 1) → Fin t → Fin 2) :
        splitE.symm ((x, y), r) ⟨2, by omega⟩ = r ⟨0, by omega⟩ := by
      rw [hs_ge _ _ _ _ (by omega)]
    have h_last (x y : Fin t → Fin 2) (r : Fin (2 * m + 1) → Fin t → Fin 2) :
        splitE.symm ((x, y), r) ⟨2 * (m + 1), by omega⟩ = r ⟨2 * m, by omega⟩ := by
      rw [hs_ge _ _ _ _ (by omega)]; exact congrArg r (Fin.ext (by dsimp; omega))
    have hW0 :
        (∏ x : Fin (m + 1), ∏ k : Fin t,
          W ⟨x.1, by omega⟩
            (splitE.symm ((a, b), eR) ⟨2 * x.1, by omega⟩ k,
              splitE.symm ((a, b), eR) ⟨2 * x.1 + 1, by omega⟩ k)
            (splitE.symm ((a', b'), oR) ⟨2 * x.1, by omega⟩ (k - 1),
              splitE.symm ((a', b'), oR) ⟨2 * x.1 + 1, by omega⟩ (k - 1))) =
        (∏ k : Fin t, W 0 (a k, b k) (a' (k - 1), b' (k - 1))) *
          ∏ i : Fin m, ∏ k : Fin t,
            W (Fin.succ ⟨i.1, by omega⟩)
              (eR ⟨2 * i.1, by omega⟩ k, eR ⟨2 * i.1 + 1, by omega⟩ k)
              (oR ⟨2 * i.1, by omega⟩ (k - 1), oR ⟨2 * i.1 + 1, by omega⟩ (k - 1)) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, mul_zero, zero_add, hs0, hs1, hw_ev, hw_od]
      rfl
    have hV0 :
        (∏ x : Fin (m + 1), ∏ k : Fin t,
          V ⟨x.1 + 1, by omega⟩
            (splitE.symm ((a', b'), oR) ⟨2 * x.1 + 1, by omega⟩ k,
              splitE.symm ((a', b'), oR) ⟨2 * x.1 + 2, by omega⟩ k)
            (splitE.symm ((a, b), eR) ⟨2 * x.1 + 1, by omega⟩ k,
              splitE.symm ((a, b), eR) ⟨2 * x.1 + 2, by omega⟩ k)) =
        (∏ k : Fin t,
            V (0 : Fin (m + 1)).succ (b' k, oR ⟨0, by omega⟩ k) (b k, eR ⟨0, by omega⟩ k)) *
          ∏ i : Fin m, ∏ k : Fin t,
            V (Fin.succ ⟨i.1 + 1, by omega⟩)
              (oR ⟨2 * i.1 + 1, by omega⟩ k, oR ⟨2 * i.1 + 2, by omega⟩ k)
              (eR ⟨2 * i.1 + 1, by omega⟩ k, eR ⟨2 * i.1 + 2, by omega⟩ k) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, mul_zero, zero_add, hs1, hv_02, hw_od, hv_ev]
      rfl
    have hWlast :
        (∏ k : Fin t, W ⟨m + 1, by omega⟩
          (splitE.symm ((a, b), eR) ⟨2 * (m + 1), by omega⟩ k, β (evIdx t k))
          (splitE.symm ((a', b'), oR) ⟨2 * (m + 1), by omega⟩ (k - 1), β (odIdx t (k - 1)))) =
        ∏ k : Fin t, W (Fin.succ ⟨m, by omega⟩)
          (eR ⟨2 * m, by omega⟩ k, β (evIdx t k))
          (oR ⟨2 * m, by omega⟩ (k - 1), β (odIdx t (k - 1))) := by
      simp only [h_last]; rfl
    rw [hs0, hs0, hW0, hV0, hWlast, Finset.prod_mul_distrib]
    ring

private def consFinEquiv (α : Type*) (k : ℕ) : (Fin (k + 1) → α) ≃ α × (Fin k → α) where
  toFun x := (x ⟨0, by omega⟩, fun i ↦ x ⟨i.1 + 1, by omega⟩)
  invFun p i := if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
  left_inv x := by
    ext i; by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte]; exact congrArg x (Fin.ext h0.symm)
    · simp only [h0, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv := fun ⟨_, _⟩ ↦ by ext i <;> simp

private lemma trace_pow_of_pos {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (t : ℕ) [NeZero t] :
    (M ^ t).trace = ∑ x : Fin t → α, ∏ k : Fin t, M (x (k + 1)) (x k) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne t)
  subst hm
  have hpow : ∀ (k : ℕ) (a b : α), (M ^ (k + 1)) a b =
      ∑ x : Fin k → α, ∏ i : Fin (k + 1),
        M (if h : i.1 = k then a else x ⟨i.1, by omega⟩)
          (if h' : i.1 = 0 then b else x ⟨i.1 - 1, by omega⟩) := by
    intro k
    induction k with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [ih]
      symm
      rw [← Equiv.sum_comp (consFinEquiv α k).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun xs _ ↦ ?_
      rw [Fin.prod_univ_succ, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hk0 : i.1 + 1 ≠ 0 := by omega
      simp only [consFinEquiv, Equiv.coe_fn_symm_mk, Fin.val_succ, hk0, ↓reduceDIte,
        Nat.add_sub_cancel]
      rcases eq_or_ne i.1 k with hik | hik <;> simp [hik]
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, hpow]
  rw [← Fintype.sum_prod_type']
  symm
  rw [← Equiv.sum_comp (consFinEquiv α m)]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [consFinEquiv, Equiv.coe_fn_mk]
  congr 2
  · by_cases him : i.1 = m
    · simp only [him, ↓reduceDIte]
      have h0 : i + 1 = ⟨0, by omega⟩ := by
        ext; simp only [Fin.val_add, Fin.val_one' (m + 1), him]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_self]
      rw [h0]
    · simp only [him, ↓reduceDIte]
      have hsucc : i + 1 = ⟨i.1 + 1, by omega⟩ := by
        ext; simp only [Fin.val_add, Fin.val_one' (m + 1)]
        have hmpos : 1 < m + 1 := by omega
        rw [Nat.mod_eq_of_lt hmpos, Nat.mod_eq_of_lt (by omega)]
      rw [hsucc]
  · by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceDIte]; exact congrArg x (Fin.ext hi0)
    · simp only [hi0, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))

private lemma trace_mul_pow {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (t : ℕ) [NeZero t] :
    ((A * B) ^ t).trace =
      ∑ z : Fin t → α, ∑ w : Fin t → α, ∏ k : Fin t, A (z (k + 1)) (w k) * B (w k) (z k) := by
  rw [trace_pow_of_pos (A * B) t]
  simp_rw [Matrix.mul_apply, Fintype.prod_sum]

private lemma trace_forwardChain_shift_eq (n t τ : ℕ) (hn : 0 < n) [NeZero t]
    (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    star (opToState (1 : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ)) ⬝ᵥ
        ((List.ofFn fun c : Fin n ↦ cellSpaceTransfer (V c) (W c) t).prod *ᵥ
          opToState (have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
            (siteShift (2 * t) ^ (2 * τ))ᴴ)) =
      ∑ eL : Fin t → Fin 2, ∑ oL : Fin t → Fin 2,
      ∑ eR : Fin t → Fin 2, ∑ oR : Fin t → Fin 2,
      ∑ z : Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2,
      ∑ w : Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2,
        (∏ k : Fin t,
          V ⟨0, hn⟩ (oL k, (z (k + 1) ⟨0, by omega⟩).1) (eL k, (w k ⟨0, by omega⟩).1) *
          star (V ⟨0, hn⟩ (oL k, (z (k + 1) ⟨0, by omega⟩).2)
            (eL k, (w k ⟨0, by omega⟩).2))) *
        (∏ k : Fin t, ∏ c : Fin (n - 1),
          foldedTwoQubitGate (V ⟨c.1 + 1, by omega⟩)
            (z (k + 1) ⟨2 * c.1 + 1, by omega⟩, z (k + 1) ⟨2 * c.1 + 2, by omega⟩)
            (w k ⟨2 * c.1 + 1, by omega⟩, w k ⟨2 * c.1 + 2, by omega⟩)) *
        (∏ k : Fin t, ∏ c : Fin (n - 1),
          foldedTwoQubitGate (W ⟨c.1, by omega⟩)
            (w k ⟨2 * c.1, by omega⟩, w k ⟨2 * c.1 + 1, by omega⟩)
            (z k ⟨2 * c.1, by omega⟩, z k ⟨2 * c.1 + 1, by omega⟩)) *
        (∏ k : Fin t,
          W ⟨n - 1, by omega⟩ ((w k ⟨2 * n - 2, by omega⟩).1, eR k)
            ((z k ⟨2 * n - 2, by omega⟩).1, oR (k - 1)) *
          star (W ⟨n - 1, by omega⟩ ((w k ⟨2 * n - 2, by omega⟩).2, eR (finShift t k τ))
            ((z k ⟨2 * n - 2, by omega⟩).2, oR (finShift t (k - 1) τ)))) := by
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  rw [list_prod_cellSpaceTransfer, kronecker_mulVec_opToState, star_opToState_dotProduct,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace]
  dsimp only
  rw [Matrix.mul_assoc]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  simp only [siteShift_conjTranspose_pow_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [Matrix.conjTranspose_apply]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← Equiv.sum_comp (timePairEquiv t).symm, Fintype.sum_prod_type]
  conv_lhs =>
    enter [2, eL, 2, oL]
    rw [← Equiv.sum_comp (timePairEquiv t).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun eL _ ↦ Finset.sum_congr rfl fun oL _ ↦
    Finset.sum_congr rfl fun eR _ ↦ Finset.sum_congr rfl fun oR _ ↦ ?_
  have hF1 := forwardChain_apply_grid m t V W ((timePairEquiv t).symm (eL, oL))
    ((timePairEquiv t).symm (eR, oR))
  have hshift_eq :
      (fun i ↦ ((timePairEquiv t).symm (eR, oR)) (finShift (2 * t) i (2 * τ))) =
        (timePairEquiv t).symm
          (fun k ↦ eR (finShift t k τ), fun k ↦ oR (finShift t k τ)) := by
    apply (timePairEquiv t).injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
    · change (timePairEquiv t).symm (eR, oR) (finShift (2 * t) (evIdx t k) (2 * τ)) = _
      rw [finShift_two_mul_evIdx, timePairEquiv_symm_evIdx]
    · change (timePairEquiv t).symm (eR, oR) (finShift (2 * t) (odIdx t k) (2 * τ)) = _
      rw [finShift_two_mul_odIdx, timePairEquiv_symm_odIdx]
  have hF2 := forwardChain_apply_grid m t V W ((timePairEquiv t).symm (eL, oL))
    ((timePairEquiv t).symm (fun k ↦ eR (finShift t k τ), fun k ↦ oR (finShift t k τ)))
  simp_rw [hshift_eq, hF1, hF2]
  simp only [star_sum, star_mul, star_prod, Finset.sum_mul]
  simp only [Finset.mul_sum]
  let packW : ((Fin (2 * m + 1) → Fin t → Fin 2) × (Fin (2 * m + 1) → Fin t → Fin 2)) ≃
      (Fin t → Fin (2 * (m + 1) - 1) → Fin 2 × Fin 2) :=
    { toFun := fun p k i ↦ (p.1 ⟨i.1, by omega⟩ k, p.2 ⟨i.1, by omega⟩ k)
      invFun := fun w ↦ (fun i k ↦ (w k ⟨i.1, by omega⟩).1, fun i k ↦ (w k ⟨i.1, by omega⟩).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let packZ : ((Fin (2 * m + 1) → Fin t → Fin 2) × (Fin (2 * m + 1) → Fin t → Fin 2)) ≃
      (Fin t → Fin (2 * (m + 1) - 1) → Fin 2 × Fin 2) :=
    { toFun := fun p k i ↦ (p.1 ⟨i.1, by omega⟩ (k - 1), p.2 ⟨i.1, by omega⟩ (k - 1))
      invFun := fun z ↦
        (fun i k ↦ (z (k + 1) ⟨i.1, by omega⟩).1, fun i k ↦ (z (k + 1) ⟨i.1, by omega⟩).2)
      left_inv := fun ⟨_, _⟩ ↦ by ext i k <;> simp [add_sub_cancel_right]
      right_inv := fun _ ↦ by ext k i <;> simp [sub_add_cancel] }
  conv_lhs => enter [2, e1]; rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp packW.symm]
  conv_lhs => enter [2, w]; rw [← Fintype.sum_prod_type', ← Equiv.sum_comp packZ.symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [packW, packZ, Equiv.coe_fn_symm_mk]
  simp_rw [timePairEquiv_symm_evIdx, timePairEquiv_symm_odIdx, sub_add_cancel]
  have hm1 : (⟨m.succ - 1, by omega⟩ : Fin m.succ) = ⟨m, by omega⟩ := Fin.ext (by dsimp)
  have h2m : (⟨2 * m.succ - 2, by omega⟩ : Fin (2 * m.succ - 1)) = ⟨2 * m, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hzero : (⟨0, hn⟩ : Fin m.succ) = 0 := rfl
  have hcast_eq : m.succ - 1 = m := by omega
  have hV_bulk :
      (∏ k : Fin t, ∏ c : Fin (m.succ - 1),
        foldedTwoQubitGate (V ⟨c.1 + 1, by omega⟩)
          (z (k + 1) ⟨2 * c.1 + 1, by omega⟩, z (k + 1) ⟨2 * c.1 + 2, by omega⟩)
          (w k ⟨2 * c.1 + 1, by omega⟩, w k ⟨2 * c.1 + 2, by omega⟩)) =
      (∏ c : Fin m, ∏ k : Fin t,
        V ⟨c.1 + 1, by omega⟩
          ((z (k + 1) ⟨2 * c.1 + 1, by omega⟩).1, (z (k + 1) ⟨2 * c.1 + 2, by omega⟩).1)
          ((w k ⟨2 * c.1 + 1, by omega⟩).1, (w k ⟨2 * c.1 + 2, by omega⟩).1)) *
      (∏ c : Fin m, ∏ k : Fin t,
        star (V ⟨c.1 + 1, by omega⟩
          ((z (k + 1) ⟨2 * c.1 + 1, by omega⟩).2, (z (k + 1) ⟨2 * c.1 + 2, by omega⟩).2)
          ((w k ⟨2 * c.1 + 1, by omega⟩).2, (w k ⟨2 * c.1 + 2, by omega⟩).2))) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_comm]
    refine Fintype.prod_equiv (finCongr hcast_eq) _ _ fun c ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ foldedTwoQubitGate_apply_prod _ _ _ _ _
  have hW_bulk :
      (∏ k : Fin t, ∏ c : Fin (m.succ - 1),
        foldedTwoQubitGate (W ⟨c.1, by omega⟩)
          (w k ⟨2 * c.1, by omega⟩, w k ⟨2 * c.1 + 1, by omega⟩)
          (z k ⟨2 * c.1, by omega⟩, z k ⟨2 * c.1 + 1, by omega⟩)) =
      (∏ c : Fin m, ∏ k : Fin t,
        W ⟨c.1, by omega⟩
          ((w k ⟨2 * c.1, by omega⟩).1, (w k ⟨2 * c.1 + 1, by omega⟩).1)
          ((z k ⟨2 * c.1, by omega⟩).1, (z k ⟨2 * c.1 + 1, by omega⟩).1)) *
      (∏ c : Fin m, ∏ k : Fin t,
        star (W ⟨c.1, by omega⟩
          ((w k ⟨2 * c.1, by omega⟩).2, (w k ⟨2 * c.1 + 1, by omega⟩).2)
          ((z k ⟨2 * c.1, by omega⟩).2, (z k ⟨2 * c.1 + 1, by omega⟩).2))) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_comm]
    refine Fintype.prod_equiv (finCongr hcast_eq) _ _ fun c ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ foldedTwoQubitGate_apply_prod _ _ _ _ _
  rw [hV_bulk, hW_bulk]
  simp only [hm1, h2m, hzero, Finset.prod_mul_distrib]
  ring

private lemma sum_prod_pair_factor (t : ℕ) (f : Fin t → Fin 2 → Fin 2 → ℂ) :
    (∑ a : Fin t → Fin 2, ∑ b : Fin t → Fin 2, ∏ k : Fin t, f k (a k) (b k)) =
      (2 : ℂ) ^ t * ∏ k : Fin t, (1 / 2 : ℂ) * ∑ x : Fin 2, ∑ y : Fin 2, f k x y := by
  let piPair : ((Fin t → Fin 2) × (Fin t → Fin 2)) ≃ (Fin t → Fin 2 × Fin 2) :=
    { toFun := fun p k ↦ (p.1 k, p.2 k)
      invFun := fun g ↦ (fun k ↦ (g k).1, fun k ↦ (g k).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    _ = ∑ p : (Fin t → Fin 2) × (Fin t → Fin 2), ∏ k : Fin t, f k (p.1 k) (p.2 k) :=
        (Fintype.sum_prod_type _).symm
    _ = ∑ q : Fin t → Fin 2 × Fin 2, ∏ k : Fin t, f k (q k).1 (q k).2 :=
        Fintype.sum_equiv piPair _ _ fun _ ↦ rfl
    _ = ∏ k : Fin t, ∑ xy : Fin 2 × Fin 2, f k xy.1 xy.2 :=
        (Fintype.prod_sum fun k (xy : Fin 2 × Fin 2) ↦ f k xy.1 xy.2).symm
    _ = ∏ k : Fin t, (2 : ℂ) * ((1 / 2 : ℂ) * ∑ x : Fin 2, ∑ y : Fin 2, f k x y) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [Fintype.sum_prod_type]; ring
    _ = (2 : ℂ) ^ t * ∏ k : Fin t, (1 / 2 : ℂ) * ∑ x : Fin 2, ∑ y : Fin 2, f k x y := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma sum_leftBoundary_factor (t : ℕ)
    (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a b : Fin t → Fin 2 × Fin 2) :
    (∑ eL : Fin t → Fin 2, ∑ oL : Fin t → Fin 2, ∏ k : Fin t,
      U (oL k, (a k).1) (eL k, (b k).1) * star (U (oL k, (a k).2) (eL k, (b k).2))) =
    (2 : ℂ) ^ t * ∏ k : Fin t, leftBoundaryMat U (a k) (b k) := by
  rw [Finset.sum_comm, sum_prod_pair_factor t (fun k o e ↦
    U (o, (a k).1) (e, (b k).1) * star (U (o, (a k).2) (e, (b k).2)))]
  simp only [leftBoundaryMat_def, Matrix.of_apply]

private lemma factor_two_pow_prod4 {t : ℕ} (a b c d r : Fin t → ℂ)
    (h : ∀ k, a k * b k * c k * d k = r k) :
    ((2 : ℂ) ^ t * ∏ k, a k) * (∏ k, b k) * (∏ k, c k) * ((2 : ℂ) ^ t * ∏ k, d k) =
      (2 : ℂ) ^ (2 * t) * ∏ k, r k := by
  calc
    ((2 : ℂ) ^ t * ∏ k, a k) * (∏ k, b k) * (∏ k, c k) * ((2 : ℂ) ^ t * ∏ k, d k) =
        ((2 : ℂ) ^ t * (2 : ℂ) ^ t) *
          ((∏ k, a k) * (∏ k, b k) * (∏ k, c k) * (∏ k, d k)) := by ring
    _ = (2 : ℂ) ^ (2 * t) * ∏ k, r k := by
        rw [← pow_add, ← two_mul, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
          ← Finset.prod_mul_distrib]
        exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ h k)

/-- Exact space-time duality identity `eq:TtoB` for `\tau = 0` (Eq. 1328):
`\langle 1 | T^n | 1 \rangle = 2^{2t} \mathrm{tr}(\mathcal{B}_{n, 0}^t)`. -/
theorem cellSpaceTransfer_eq_foldedTransferBZero (n t : ℕ) (hn : 0 < n) [NeZero t]
    (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    star (opToState (1 : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ)) ⬝ᵥ
        ((List.ofFn fun c : Fin n ↦ cellSpaceTransfer (V c) (W c) t).prod *ᵥ
          opToState (1 : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ)) =
      (2 : ℂ) ^ (2 * t) * ((foldedTransferBZero n hn V W) ^ t).trace := by
  have hT := trace_forwardChain_shift_eq n t 0 hn V W
  simp only [mul_zero, pow_zero, Matrix.conjTranspose_one, finShift_zero] at hT
  rw [hT, foldedTransferBZero_def, trace_mul_pow _ _ t, Finset.mul_sum]
  conv_lhs =>
    enter [2, eL, 2, oL, 2, eR]; rw [Finset.sum_comm]; enter [2, z]; rw [Finset.sum_comm]
  conv_lhs => enter [2, eL, 2, oL]; rw [Finset.sum_comm]; enter [2, z]; rw [Finset.sum_comm]
  conv_lhs => enter [2, eL]; rw [Finset.sum_comm]; enter [2, z]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]; enter [2, z]; rw [Finset.sum_comm]
  conv_rhs => enter [2, z]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_leftBoundary_factor t (V ⟨0, hn⟩)
    (fun k ↦ z (k + 1) ⟨0, by omega⟩) (fun k ↦ w k ⟨0, by omega⟩)]
  let shiftOR : (Fin t → Fin 2) ≃ (Fin t → Fin 2) :=
    { toFun := fun f k ↦ f (k - 1)
      invFun := fun f k ↦ f (k + 1)
      left_inv := fun f ↦ by ext k; simp [add_sub_cancel_right]
      right_inv := fun f ↦ by ext k; simp [sub_add_cancel] }
  have hright :
      (∑ eR : Fin t → Fin 2, ∑ oR : Fin t → Fin 2, ∏ k : Fin t,
        W ⟨n - 1, by omega⟩ ((w k ⟨2 * n - 2, by omega⟩).1, eR k)
          ((z k ⟨2 * n - 2, by omega⟩).1, oR (k - 1)) *
        star (W ⟨n - 1, by omega⟩ ((w k ⟨2 * n - 2, by omega⟩).2, eR k)
          ((z k ⟨2 * n - 2, by omega⟩).2, oR (k - 1)))) =
      (2 : ℂ) ^ t * ∏ k : Fin t,
        rightBoundaryMat (W ⟨n - 1, by omega⟩) (w k ⟨2 * n - 2, by omega⟩)
          (z k ⟨2 * n - 2, by omega⟩) := by
    conv_lhs => enter [2, eR]; rw [← Equiv.sum_comp shiftOR.symm]
    simp only [shiftOR, Equiv.coe_fn_symm_mk, sub_add_cancel]
    rw [sum_prod_pair_factor t (fun k e o ↦
      W ⟨n - 1, by omega⟩ ((w k ⟨2 * n - 2, by omega⟩).1, e)
        ((z k ⟨2 * n - 2, by omega⟩).1, o) *
      star (W ⟨n - 1, by omega⟩ ((w k ⟨2 * n - 2, by omega⟩).2, e)
        ((z k ⟨2 * n - 2, by omega⟩).2, o)))]
    simp only [rightBoundaryMat_def, Matrix.of_apply]
  rw [hright]
  simp only [foldedLayerV0_apply, foldedLayerW0_apply]
  exact factor_two_pow_prod4 _ _ _ _ _ fun k ↦ by ring

private lemma sum_delayWires_collapse (t τ : ℕ) [NeZero t] [NeZero τ]
    (g : (Fin t → Fin 2 × Fin 2) → (Fin t → Fin 2 × Fin 2) → ℂ) :
    ∑ zD : Fin t → Fin τ → Fin 2 × Fin 2,
    ∑ wD : Fin t → Fin τ → Fin 2 × Fin 2,
      (∏ k : Fin t,
        foldedShiftMat τ (zD (k + 1)) (wD k) *
        (if (fun d : Fin (τ - 1) ↦ wD k ⟨d.1 + 1, by omega⟩) =
            (fun d : Fin (τ - 1) ↦ zD k ⟨d.1 + 1, by omega⟩) then 1 else 0)) *
      g (fun k ↦ zD k ⟨0, NeZero.pos τ⟩) (fun k ↦ wD k ⟨0, NeZero.pos τ⟩) =
    ∑ v : Fin t → Fin 2 × Fin 2, g v (fun k ↦ v (finShift t k τ)) := by
  let P (zD wD : Fin t → Fin τ → Fin 2 × Fin 2) : Prop :=
    (∀ k : Fin t, zD (k + 1) = fun d ↦ wD k (d + 1)) ∧
    (∀ k : Fin t, (fun d : Fin (τ - 1) ↦ wD k ⟨d.1 + 1, by omega⟩) =
      fun d : Fin (τ - 1) ↦ zD k ⟨d.1 + 1, by omega⟩)
  have hterm (zD wD : Fin t → Fin τ → Fin 2 × Fin 2) :
      (∏ k : Fin t, foldedShiftMat τ (zD (k + 1)) (wD k) *
        (if (fun d : Fin (τ - 1) ↦ wD k ⟨d.1 + 1, by omega⟩) =
            (fun d : Fin (τ - 1) ↦ zD k ⟨d.1 + 1, by omega⟩) then 1 else 0)) *
        g (fun k ↦ zD k ⟨0, NeZero.pos τ⟩) (fun k ↦ wD k ⟨0, NeZero.pos τ⟩) =
      if P zD wD then g (fun k ↦ zD k ⟨0, NeZero.pos τ⟩) (fun k ↦ wD k ⟨0, NeZero.pos τ⟩)
      else 0 := by
    by_cases hP : P zD wD
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hP h)]
      rw [Finset.prod_eq_one fun k _ ↦ by simp [hP.1 k, hP.2 k], one_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hP)]
      have hzero : ∃ k : Fin t, foldedShiftMat τ (zD (k + 1)) (wD k) *
          (if (fun d : Fin (τ - 1) ↦ wD k ⟨d.1 + 1, by omega⟩) =
              (fun d : Fin (τ - 1) ↦ zD k ⟨d.1 + 1, by omega⟩) then 1 else 0) = 0 := by
        by_contra hall; push Not at hall
        exact hP ⟨fun k ↦ by by_contra hne; exact hall k (by simp [hne]),
          fun k ↦ by by_contra hne; exact hall k (by simp [hne])⟩
      rcases hzero with ⟨k, hk⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk, zero_mul]
  let zDOf (v : Fin t → Fin 2 × Fin 2) : Fin t → Fin τ → Fin 2 × Fin 2 :=
    fun k d ↦ v (finShift t k d.1)
  let wDOf (v : Fin t → Fin 2 × Fin 2) : Fin t → Fin τ → Fin 2 × Fin 2 :=
    fun k d ↦ if d.1 = 0 then v (finShift t k τ) else v (finShift t k d.1)
  have hvalid (v : Fin t → Fin 2 × Fin 2) : P (zDOf v) (wDOf v) := by
    refine ⟨fun k ↦ funext fun d ↦ ?_, fun k ↦ funext fun d ↦ ?_⟩
    · dsimp [zDOf, wDOf]
      by_cases hd : d.1 + 1 < τ
      · have hval : (d + 1).1 = d.1 + 1 := by
          simp only [Fin.val_add]; rw [Fin.val_one' τ]
          rw [Nat.mod_eq_of_lt (by omega : 1 < τ), Nat.mod_eq_of_lt hd]
        have hne : (d + 1).1 ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hval, finShift_one_add]
      · have hdeq : d.1 + 1 = τ := by have := d.2; omega
        have hval : (d + 1).1 = 0 := by
          simp only [Fin.val_add]; rw [Fin.val_one' τ, Nat.add_mod_mod, hdeq, Nat.mod_self]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hval h), finShift_one_add, hdeq]
    · simp [zDOf, wDOf]
  have huniq (zD wD : Fin t → Fin τ → Fin 2 × Fin 2) (hP : P zD wD) :
      zD = zDOf (fun k ↦ zD k ⟨0, NeZero.pos τ⟩) ∧
        wD = wDOf (fun k ↦ zD k ⟨0, NeZero.pos τ⟩) := by
    have hz_ind : ∀ (j : ℕ) (hj : j < τ) (k : Fin t),
        zD k ⟨j, hj⟩ = zD (finShift t k j) ⟨0, NeZero.pos τ⟩ := by
      intro j; induction j with
      | zero => intro _ k; simp [finShift_zero]
      | succ j ih =>
        intro hj k
        have hshift_eq : (⟨j, by omega⟩ : Fin τ) + 1 = ⟨j + 1, hj⟩ := by
          ext; simp only [Fin.val_add]; rw [Fin.val_one' τ]
          rw [Nat.mod_eq_of_lt (by omega : 1 < τ), Nat.mod_eq_of_lt hj]
        have hp1 := congr_fun (hP.1 k) ⟨j, by omega⟩
        have hp2 := congr_fun (hP.2 k) ⟨j, by omega⟩
        rw [hshift_eq] at hp1
        rw [← hp2, ← hp1, ih (by omega) (k + 1), finShift_one_add]
    refine ⟨funext fun k ↦ funext fun ⟨j, hj⟩ ↦ hz_ind j hj k, ?_⟩
    refine funext fun k ↦ funext fun ⟨d, hd⟩ ↦ ?_
    by_cases hd0 : d = 0
    · subst hd0
      have hlast : (⟨τ - 1, by omega⟩ : Fin τ) + 1 = ⟨0, NeZero.pos τ⟩ := by
        ext; simp only [Fin.val_add]; rw [Fin.val_one' τ, Nat.add_mod_mod]
        rw [show τ - 1 + 1 = τ by omega, Nat.mod_self]
      have hp1 := congr_fun (hP.1 k) ⟨τ - 1, by omega⟩
      rw [hlast] at hp1
      simp only [wDOf, ↓reduceIte]
      rw [← hp1, hz_ind (τ - 1) (by omega) (k + 1), finShift_one_add, show τ - 1 + 1 = τ by omega]
    · have hp2 := congr_fun (hP.2 k) ⟨d - 1, by omega⟩
      have hmk : (⟨d - 1 + 1, by omega⟩ : Fin τ) = ⟨d, hd⟩ := Fin.ext (by dsimp; omega)
      rw [hmk] at hp2
      simp only [wDOf, hd0, ↓reduceIte]
      rw [hp2, hz_ind d hd k]
  have hsum_eq :
      (∑ zD : Fin t → Fin τ → Fin 2 × Fin 2,
        ∑ wD : Fin t → Fin τ → Fin 2 × Fin 2,
          (∏ k : Fin t,
            foldedShiftMat τ (zD (k + 1)) (wD k) *
            (if (fun d : Fin (τ - 1) ↦ wD k ⟨d.1 + 1, by omega⟩) =
                (fun d : Fin (τ - 1) ↦ zD k ⟨d.1 + 1, by omega⟩) then 1 else 0)) *
          g (fun k ↦ zD k ⟨0, NeZero.pos τ⟩) (fun k ↦ wD k ⟨0, NeZero.pos τ⟩)) =
      ∑ zD : Fin t → Fin τ → Fin 2 × Fin 2,
      ∑ wD : Fin t → Fin τ → Fin 2 × Fin 2,
        if P zD wD then g (fun k ↦ zD k ⟨0, NeZero.pos τ⟩) (fun k ↦ wD k ⟨0, NeZero.pos τ⟩)
        else 0 :=
    Finset.sum_congr rfl fun zD _ ↦ Finset.sum_congr rfl fun wD _ ↦ hterm zD wD
  have hfil :
      (∑ q : (Fin t → Fin τ → Fin 2 × Fin 2) × (Fin t → Fin τ → Fin 2 × Fin 2),
        if P q.1 q.2 then
          g (fun k ↦ q.1 k ⟨0, NeZero.pos τ⟩) (fun k ↦ q.2 k ⟨0, NeZero.pos τ⟩)
        else 0) =
      ∑ q ∈ Finset.univ.filter
          (fun q : (Fin t → Fin τ → Fin 2 × Fin 2) × (Fin t → Fin τ → Fin 2 × Fin 2) ↦
            P q.1 q.2),
        g (fun k ↦ q.1 k ⟨0, NeZero.pos τ⟩) (fun k ↦ q.2 k ⟨0, NeZero.pos τ⟩) :=
    (Finset.sum_filter
      (fun q : (Fin t → Fin τ → Fin 2 × Fin 2) × (Fin t → Fin τ → Fin 2 × Fin 2) ↦ P q.1 q.2)
      (fun q ↦ g (fun k ↦ q.1 k ⟨0, NeZero.pos τ⟩)
        (fun k ↦ q.2 k ⟨0, NeZero.pos τ⟩))).symm
  have hcoe :
      (∑ q ∈ Finset.univ.filter
          (fun q : (Fin t → Fin τ → Fin 2 × Fin 2) × (Fin t → Fin τ → Fin 2 × Fin 2) ↦
            P q.1 q.2),
        g (fun k ↦ q.1 k ⟨0, NeZero.pos τ⟩) (fun k ↦ q.2 k ⟨0, NeZero.pos τ⟩)) =
      ∑ p : {p : (Fin t → Fin τ → Fin 2 × Fin 2) × (Fin t → Fin τ → Fin 2 × Fin 2) //
          p ∈ Finset.univ.filter fun q ↦ P q.1 q.2},
        g (fun k ↦ p.1.1 k ⟨0, NeZero.pos τ⟩) (fun k ↦ p.1.2 k ⟨0, NeZero.pos τ⟩) :=
    (Finset.sum_coe_sort
      (Finset.univ.filter
        (fun q : (Fin t → Fin τ → Fin 2 × Fin 2) × (Fin t → Fin τ → Fin 2 × Fin 2) ↦
          P q.1 q.2))
      (fun q ↦ g (fun k ↦ q.1 k ⟨0, NeZero.pos τ⟩) (fun k ↦ q.2 k ⟨0, NeZero.pos τ⟩))).symm
  rw [hsum_eq, ← Fintype.sum_prod_type', hfil, hcoe]
  let delayEquiv : (Fin t → Fin 2 × Fin 2) ≃
      {p : (Fin t → Fin τ → Fin 2 × Fin 2) × (Fin t → Fin τ → Fin 2 × Fin 2) //
        p ∈ Finset.univ.filter fun q ↦ P q.1 q.2} :=
    { toFun := fun v ↦ ⟨(zDOf v, wDOf v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid v⟩⟩
      invFun := fun p k ↦ p.1.1 k ⟨0, NeZero.pos τ⟩
      left_inv := fun _ ↦ by ext k <;> simp [zDOf, finShift_zero]
      right_inv := fun ⟨⟨zD, wD⟩, hp⟩ ↦ by
        have ⟨hz, hw⟩ := huniq zD wD (Finset.mem_filter.mp hp).2
        exact Subtype.ext (Prod.ext hz.symm hw.symm) }
  exact (Fintype.sum_equiv delayEquiv _ _ fun v ↦ by
    simp [delayEquiv, zDOf, wDOf, finShift_zero]).symm

/-- Exact space-time duality identity `eq:TtoB` for `\tau > 0` (line 1420):
`\langle 1 | T^n | \Pi_{2t}^{2\tau\dagger} \rangle = 2^{2t} \mathrm{tr}(\mathcal{B}_{n, \tau}^t)`.
-/
theorem cellSpaceTransfer_eq_foldedTransferBTau (n t τ : ℕ) (hn : 0 < n) (hτ : 0 < τ) [NeZero t]
    (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    star (opToState (1 : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ)) ⬝ᵥ
        ((List.ofFn fun c : Fin n ↦ cellSpaceTransfer (V c) (W c) t).prod *ᵥ
          opToState (have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
            (siteShift (2 * t) ^ (2 * τ))ᴴ)) =
      (2 : ℂ) ^ (2 * t) * ((foldedTransferBTau n τ hn hτ V W) ^ t).trace := by
  have : NeZero τ := ⟨hτ.ne'⟩
  rw [trace_forwardChain_shift_eq n t τ hn V W, foldedTransferBTau_def, trace_mul_pow _ _ t]
  let splitBD : (Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) ≃
      (Fin (2 * n - 1) → Fin 2 × Fin 2) × (Fin τ → Fin 2 × Fin 2) :=
    { toFun := fun σ ↦ (fun i ↦ σ ⟨i.1, by omega⟩, fun d ↦ σ ⟨2 * n - 1 + d.1, by omega⟩)
      invFun := fun p i ↦
        if h : i.1 < 2 * n - 1 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - (2 * n - 1), by omega⟩
      left_inv := fun σ ↦ by
        ext1 ⟨i, hi⟩; by_cases h : i < 2 * n - 1
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by simp) (funext fun d ↦ by
        have hne : ¬ (2 * n - 1 + d.1 < 2 * n - 1) := by omega
        simp [hne]) }
  let splitTime : (Fin t → Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) ≃
      (Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2) × (Fin t → Fin τ → Fin 2 × Fin 2) :=
    { toFun := fun z ↦ (fun k ↦ (splitBD (z k)).1, fun k ↦ (splitBD (z k)).2)
      invFun := fun p k ↦ splitBD.symm (p.1 k, p.2 k)
      left_inv := fun z ↦ by ext1 k; exact splitBD.left_inv (z k)
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext
        (funext fun k ↦ congrArg Prod.fst (splitBD.right_inv (a k, b k)))
        (funext fun k ↦ congrArg Prod.snd (splitBD.right_inv (a k, b k))) }
  have hterm (zB wB : Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2)
      (zD wD : Fin t → Fin τ → Fin 2 × Fin 2) :
      (∏ k : Fin t,
        foldedLayerVTau n τ hn hτ V
          (splitTime.symm (zB, zD) (k + 1)) (splitTime.symm (wB, wD) k) *
        foldedLayerWTau n τ hn hτ W
          (splitTime.symm (wB, wD) k) (splitTime.symm (zB, zD) k)) =
      ((∏ k : Fin t, leftBoundaryMat (V ⟨0, hn⟩) (zB (k + 1) ⟨0, by omega⟩)
          (wB k ⟨0, by omega⟩)) *
        (∏ k : Fin t, ∏ c : Fin (n - 1),
          foldedTwoQubitGate (V ⟨c.1 + 1, by omega⟩)
            (zB (k + 1) ⟨2 * c.1 + 1, by omega⟩, zB (k + 1) ⟨2 * c.1 + 2, by omega⟩)
            (wB k ⟨2 * c.1 + 1, by omega⟩, wB k ⟨2 * c.1 + 2, by omega⟩)) *
        (∏ k : Fin t, ∏ c : Fin (n - 1),
          foldedTwoQubitGate (W ⟨c.1, by omega⟩)
            (wB k ⟨2 * c.1, by omega⟩, wB k ⟨2 * c.1 + 1, by omega⟩)
            (zB k ⟨2 * c.1, by omega⟩, zB k ⟨2 * c.1 + 1, by omega⟩))) *
      ((∏ k : Fin t, foldedShiftMat τ (zD (k + 1)) (wD k) *
        (if (fun d : Fin (τ - 1) ↦ wD k ⟨d.1 + 1, by omega⟩) =
            (fun d : Fin (τ - 1) ↦ zD k ⟨d.1 + 1, by omega⟩) then 1 else 0)) *
        ∏ k : Fin t, cornerBoundaryMat (W ⟨n - 1, by omega⟩)
          (wB k ⟨2 * n - 2, by omega⟩, wD k ⟨0, hτ⟩)
          (zB k ⟨2 * n - 2, by omega⟩, zD k ⟨0, hτ⟩)) := by
    have hbulk (k : Fin t) (i : ℕ) (hi : i < 2 * n - 1) (hi' : i < 2 * n - 1 + τ)
        (uB : Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2) (uD : Fin t → Fin τ → Fin 2 × Fin 2) :
        splitTime.symm (uB, uD) k ⟨i, hi'⟩ = uB k ⟨i, hi⟩ := by
      simp [splitTime, splitBD, hi]
    have hdel (k : Fin t) (j : ℕ) (hj : 2 * n - 1 ≤ j) (hj' : j < 2 * n - 1 + τ)
        (uB : Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2) (uD : Fin t → Fin τ → Fin 2 × Fin 2) :
        splitTime.symm (uB, uD) k ⟨j, hj'⟩ = uD k ⟨j - (2 * n - 1), by omega⟩ := by
      have hlt : ¬ j < 2 * n - 1 := by omega
      simp [splitTime, splitBD, hlt]
    have hb0 (k : Fin t) (uB : Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2)
        (uD : Fin t → Fin τ → Fin 2 × Fin 2) :
        splitTime.symm (uB, uD) k ⟨0, by omega⟩ = uB k ⟨0, by omega⟩ :=
      hbulk k 0 (by omega) _ uB uD
    have hb_v1 (k : Fin t) (c : Fin (n - 1)) (uB : Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2)
        (uD : Fin t → Fin τ → Fin 2 × Fin 2) :
        splitTime.symm (uB, uD) k ⟨2 * c.1 + 1, by omega⟩ = uB k ⟨2 * c.1 + 1, by omega⟩ :=
      hbulk k (2 * c.1 + 1) (by omega) _ uB uD
    have hb_v2 (k : Fin t) (c : Fin (n - 1)) (uB : Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2)
        (uD : Fin t → Fin τ → Fin 2 × Fin 2) :
        splitTime.symm (uB, uD) k ⟨2 * c.1 + 2, by omega⟩ = uB k ⟨2 * c.1 + 2, by omega⟩ :=
      hbulk k (2 * c.1 + 2) (by omega) _ uB uD
    have hb_w0 (k : Fin t) (c : Fin (n - 1)) (uB : Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2)
        (uD : Fin t → Fin τ → Fin 2 × Fin 2) :
        splitTime.symm (uB, uD) k ⟨2 * c.1, by omega⟩ = uB k ⟨2 * c.1, by omega⟩ :=
      hbulk k (2 * c.1) (by omega) _ uB uD
    have hb_last (k : Fin t) (uB : Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2)
        (uD : Fin t → Fin τ → Fin 2 × Fin 2) :
        splitTime.symm (uB, uD) k ⟨2 * n - 2, by omega⟩ = uB k ⟨2 * n - 2, by omega⟩ :=
      hbulk k (2 * n - 2) (by omega) _ uB uD
    have hd_all (k : Fin t) (d : Fin τ) (uB : Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2)
        (uD : Fin t → Fin τ → Fin 2 × Fin 2) :
        splitTime.symm (uB, uD) k ⟨2 * n - 1 + d.1, by omega⟩ = uD k d := by
      rw [hdel k (2 * n - 1 + d.1) (by omega) _ uB uD]
      congr 1; ext; dsimp; omega
    have hd_0 (k : Fin t) (uB : Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2)
        (uD : Fin t → Fin τ → Fin 2 × Fin 2) :
        splitTime.symm (uB, uD) k ⟨2 * n - 1, by omega⟩ = uD k ⟨0, hτ⟩ := by
      rw [hdel k (2 * n - 1) (by omega) _ uB uD]
      congr 1; ext; dsimp; omega
    have hd_s (k : Fin t) (d : Fin (τ - 1)) (uB : Fin t → Fin (2 * n - 1) → Fin 2 × Fin 2)
        (uD : Fin t → Fin τ → Fin 2 × Fin 2) :
        splitTime.symm (uB, uD) k ⟨2 * n + d.1, by omega⟩ = uD k ⟨d.1 + 1, by omega⟩ := by
      rw [hdel k (2 * n + d.1) (by omega) _ uB uD]
      congr 1; ext; dsimp; omega
    simp_rw [foldedLayerVTau_apply, foldedLayerWTau_apply,
      hb0, hb_v1, hb_v2, hb_w0, hb_last, hd_all, hd_0, hd_s, Finset.prod_mul_distrib]
    ring
  conv_rhs =>
    enter [2]
    rw [← Equiv.sum_comp splitTime.symm, Fintype.sum_prod_type]
    enter [2, zB, 2, zD]
    rw [← Equiv.sum_comp splitTime.symm, Fintype.sum_prod_type]
  conv_rhs =>
    enter [2]
    enter [2, zB]; rw [Finset.sum_comm]
    enter [2, wB, 2, zD, 2, wD]; rw [hterm]
  conv_rhs =>
    enter [2, 2, zB, 2, wB]
    tactic => simp_rw [← Finset.mul_sum]
    enter [2]
    tactic => exact sum_delayWires_collapse t τ (fun z0 w0 ↦
      ∏ k : Fin t, cornerBoundaryMat (W ⟨n - 1, by omega⟩)
        (wB k ⟨2 * n - 2, by omega⟩, w0 k)
        (zB k ⟨2 * n - 2, by omega⟩, z0 k))
  conv_lhs =>
    enter [2, eL, 2, oL, 2, eR]; rw [Finset.sum_comm]; enter [2, z]; rw [Finset.sum_comm]
  conv_lhs => enter [2, eL, 2, oL]; rw [Finset.sum_comm]; enter [2, z]; rw [Finset.sum_comm]
  conv_lhs => enter [2, eL]; rw [Finset.sum_comm]; enter [2, z]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]; enter [2, z]; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  conv_rhs => enter [2, zB]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun zB _ ↦ Finset.sum_congr rfl fun wB _ ↦ ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_leftBoundary_factor t (V ⟨0, hn⟩)
    (fun k ↦ zB (k + 1) ⟨0, by omega⟩) (fun k ↦ wB k ⟨0, by omega⟩)]
  let vEquiv : ((Fin t → Fin 2) × (Fin t → Fin 2)) ≃ (Fin t → Fin 2 × Fin 2) :=
    { toFun := fun p k ↦ (p.2 (k - 1), p.1 k)
      invFun := fun v ↦ (fun k ↦ (v k).2, fun k ↦ (v (k + 1)).1)
      left_inv := fun ⟨_, _⟩ ↦ by ext k <;> simp [add_sub_cancel_right]
      right_inv := fun _ ↦ by ext k <;> simp [sub_add_cancel] }
  have hcorner :
      (2 : ℂ) ^ t *
        (∑ v : Fin t → Fin 2 × Fin 2, ∏ k : Fin t,
          cornerBoundaryMat (W ⟨n - 1, by omega⟩)
            (wB k ⟨2 * n - 2, by omega⟩, v (finShift t k τ))
            (zB k ⟨2 * n - 2, by omega⟩, v k)) =
      ∑ eR : Fin t → Fin 2, ∑ oR : Fin t → Fin 2, ∏ k : Fin t,
        W ⟨n - 1, by omega⟩ ((wB k ⟨2 * n - 2, by omega⟩).1, eR k)
          ((zB k ⟨2 * n - 2, by omega⟩).1, oR (k - 1)) *
        star (W ⟨n - 1, by omega⟩ ((wB k ⟨2 * n - 2, by omega⟩).2, eR (finShift t k τ))
          ((zB k ⟨2 * n - 2, by omega⟩).2, oR (finShift t (k - 1) τ))) := by
    calc
      _ = (2 : ℂ) ^ t * ∑ p : (Fin t → Fin 2) × (Fin t → Fin 2), ∏ k : Fin t,
            cornerBoundaryMat (W ⟨n - 1, by omega⟩)
              (wB k ⟨2 * n - 2, by omega⟩, vEquiv p (finShift t k τ))
              (zB k ⟨2 * n - 2, by omega⟩, vEquiv p k) :=
          congrArg ((2 : ℂ) ^ t * ·) (Fintype.sum_equiv vEquiv _ _ fun _ ↦ rfl).symm
      _ = ∑ eR : Fin t → Fin 2, ∑ oR : Fin t → Fin 2, (2 : ℂ) ^ t * ∏ k : Fin t,
            cornerBoundaryMat (W ⟨n - 1, by omega⟩)
              (wB k ⟨2 * n - 2, by omega⟩, vEquiv (eR, oR) (finShift t k τ))
              (zB k ⟨2 * n - 2, by omega⟩, vEquiv (eR, oR) k) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
      _ = _ := by
          refine Finset.sum_congr rfl fun eR _ ↦ Finset.sum_congr rfl fun oR _ ↦ ?_
          rw [show (2 : ℂ) ^ t = ∏ _k : Fin t, (2 : ℂ) by simp, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          simp only [vEquiv, Equiv.coe_fn_mk, cornerBoundaryMat_apply_prod, ← finShift_sub_one]
          ring
  rw [← hcorner]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [show (2 : ℂ) ^ (2 * t) = (2 : ℂ) ^ t * (2 : ℂ) ^ t by rw [← pow_add, two_mul]]
  ring

end Papers.arxiv_2402_19096
