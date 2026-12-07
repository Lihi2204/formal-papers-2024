module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, "On split families of Thue
   equations with linear recurrence sequences as factors", arXiv:2406.01111,
   https://arxiv.org/abs/2406.01111. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01111.DoubleExpLowerBound

/-!
# Cramer's Rule Bounds and Two-Term Root Approximations

This module develops Equations (10)–(11) (`eq:cramer`, `eq:cramerlincomb`) and the two-term
asymptotic expansions of the dominant roots $\alpha^{(d-1)}(n)$ and $\alpha^{(d-2)}(n)$ from
Tobias Hilgart, *"On split families of Thue equations with linear recurrence sequences as
factors"* (`arXiv:2406.01111v1`):

1. **Cramer's rule (`cramerCoeffU`, `cramerCoeffV`, `cramer_lincomb_bound`)**: solving
   Equation (9) on the $(d - 1) \times (d - 1)$ system indexed by $i \ne j$ for $R_{G_n} b_k / I_n$
   with the repaired error bound $O(n^{d-2}\gamma_\epsilon(j)^{-n})$ (see
   `README.md`, `## Formalization Notes`), and bounding
   $|b_k| / I_n = O(\log|y| + 1)$ (`unit_exponent_div_index_upper`).
2. **Two-term dominant root expansions (`approxRoot_last_twoTerm`, `approxRoot_penult_twoTerm`)**:
   refining Lemma 3 (`lem:rootapprox`) to extract the secondary $\delta_{d-1}^n$ term in
   $\alpha^{(d-1)}(n)$ and $\alpha^{(d-2)}(n)$.
-/

public section

open Filter Module NumberField NumberField.InfinitePlace NumberField.Units
open Polynomial TauCeti.GlobalNumberFields TauCeti.NumberField TauCeti.NumberField.Units
open scoped BigOperators NumberField

namespace Papers.arxiv_2406_01111

namespace SplitRecurrenceFamily

variable {d : ℕ} (F : SplitRecurrenceFamily d)
/-! ### Cramer's Rule on $M_j(n)$ (Equations (10)–(11)) -/

/-- The Cramer determinant $u_k(n, j)$ obtained by replacing column $k$ of $M_j(n)$ with the
all-ones vector $\mathbf{1}$. -/
@[expose] noncomputable def cramerCoeffU (n : ℕ) (j : Fin d) (k : Fin (d - 1)) : ℝ :=
  ((F.typeSubmatrix n j).updateCol k (fun _ ↦ 1)).det

/-- The Cramer determinant $v_k(n, j)$ obtained by replacing column $k$ of $M_j(n)$ with the
vector $(\log|\eta_j^{(i)}(n)|)_{i \ne j}$. -/
@[expose] noncomputable def cramerCoeffV (n : ℕ) (j : Fin d) (k : Fin (d - 1)) : ℝ :=
  ((F.typeSubmatrix n j).updateCol k (fun r ↦ Real.log |F.eta n (F.skipIdx j r) j|)).det

/-- Determinant bound when one column has entries bounded by `E` and all other columns have
entries bounded by `B`: $|\det A| \le m! \cdot B^{m-1} \cdot E$. -/
private theorem abs_det_updateCol_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (k : Fin m) (v : Fin m → ℝ) {B E : ℝ} (hE : 0 ≤ E)
    (hM : ∀ r c, c ≠ k → |M r c| ≤ B) (hv : ∀ r, |v r| ≤ E) :
    |(M.updateCol k v).det| ≤ (m.factorial : ℝ) * B ^ (m - 1) * E := by
  rw [Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      |(Equiv.Perm.sign σ : ℝ) * ∏ r : Fin m, (M.updateCol k v) (σ r) r| ≤
        B ^ (m - 1) * E := by
    intro σ _
    rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul, Finset.abs_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hk_term : |(M.updateCol k v) (σ k) k| ≤ E := by
      simp only [Matrix.updateCol_self]
      exact hv (σ k)
    have hrest_term : ∏ c ∈ Finset.univ.erase k, |(M.updateCol k v) (σ c) c| ≤
        B ^ (m - 1) := by
      calc ∏ c ∈ Finset.univ.erase k, |(M.updateCol k v) (σ c) c|
          ≤ ∏ _c ∈ Finset.univ.erase k, B := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun c hc ↦ ?_
            have hne : c ≠ k := (Finset.mem_erase.mp hc).1
            simp only [Matrix.updateCol_ne hne]
            exact hM (σ c) c hne
        _ = B ^ (m - 1) := by simp
    calc |(M.updateCol k v) (σ k) k| *
          ∏ c ∈ Finset.univ.erase k, |(M.updateCol k v) (σ c) c|
        ≤ E * B ^ (m - 1) := mul_le_mul hk_term hrest_term (by positivity) hE
      _ = B ^ (m - 1) * E := mul_comm _ _
  calc |∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, (M.updateCol k v) (σ r) r|
      ≤ ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, (M.updateCol k v) (σ r) r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), B ^ (m - 1) * E :=
        Finset.sum_le_sum hterm
    _ = (m.factorial : ℝ) * B ^ (m - 1) * E := by
        simp [Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- **Equations (10)–(11) (`eq:cramer`, `eq:cramerlincomb`, repaired)**: Cramer's rule applied
to the unit-exponent system (Equation (9)) and linear combinations thereof, with the repaired error
bound $O(n^{d-2} \gamma_\epsilon(j)^{-n})$ (see `README.md`, `## Formalization Notes`). -/
theorem cramer_lincomb_bound :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (hn : F.rootThreshold ≤ n),
      ∀ {x y : ℤ}, |thueSplitEval d F.G n x y| = 1 → 2 ≤ |y| →
      ∀ {j : Fin d}, F.IsSolutionType n x y j →
      ∀ (b : Fin (d - 1) → ℤ),
        (have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
         have hr : rank (F.FieldK n) = d - 1 := by
           have hfin := (F.finrank_and_isTotallyReal_fieldK hn).1
           have htot := (F.finrank_and_isTotallyReal_fieldK hn).2
           unfold rank
           rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfin]
         let u : Fin (rank (F.FieldK n)) → (𝓞 (F.FieldK n))ˣ := fun c ↦
           F.etaUnit hn ⟨c.1, by omega⟩
         let idx : ℕ := (Subgroup.closure (Set.range u) ⊔ torsion (F.FieldK n)).relIndex
           (orderUnitsSubgroup (F.orderAlpha hn) ⊔ torsion (F.FieldK n))
         (∀ i : Fin d, Real.log |F.betaConj n x y i| =
           ∑ c : Fin (d - 1), ((b c : ℝ) / (idx : ℝ)) * Real.log |F.eta n i ⟨c.1, by omega⟩|) →
         ∀ (lam0 : ℤ) (lam : Fin (d - 1) → ℤ),
           let bLin : ℤ := lam0 * (idx : ℤ) + ∑ k : Fin (d - 1), lam k * b k
           let uLin : ℝ := ∑ k : Fin (d - 1), (lam k : ℝ) * F.cramerCoeffU n j k
           let vLin : ℝ := (lam0 : ℝ) * (F.typeSubmatrix n j).det +
             ∑ k : Fin (d - 1), (lam k : ℝ) * F.cramerCoeffV n j k
           |(F.typeSubmatrix n j).det * ((bLin : ℝ) / (idx : ℝ)) -
               (uLin * Real.log |(y : ℝ)| + vLin)| ≤
             (∑ k : Fin (d - 1), |(lam k : ℝ)|) * C * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n) := by
  have hd := F.hd
  have hnePair : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨C₈, hC₈, n₈, hn₈⟩ := F.log_abs_betaConj_approx
  obtain ⟨cR₁, _, _, nReg, hcR₁, _, _, hnReg⟩ := F.lem_regNindex
  choose cEnt hcEnt nEnt hnEnt using fun p : Fin d × Fin d ↦ F.log_abs_eta_isBigO p.1 p.2
  let Bmax : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty cEnt
  have hBmax_pos : 0 < Bmax := by
    obtain ⟨p, hp⟩ := Finset.univ_nonempty (α := Fin d × Fin d)
    have h1 := hcEnt p
    have h2 := Finset.le_sup' cEnt hp
    dsimp [Bmax]; linarith
  let Nent : ℕ := Finset.univ.sup nEnt
  let C : ℝ := ((d - 1).factorial : ℝ) * Bmax ^ (d - 2) * C₈
  refine ⟨C, by positivity, max (max (max F.rootThreshold n₈) nReg) (max Nent 1),
    fun n hn hn_rt x y hsol hy2 j hj b hb lam0 lam ↦ ?_⟩
  have hn_n₈ : n₈ ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_nReg : nReg ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn_Nent : Nent ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn_1 : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_pos_0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn_rt⟩
  have hfinK := (F.finrank_and_isTotallyReal_fieldK hn_rt).1
  have htotK := (F.finrank_and_isTotallyReal_fieldK hn_rt).2
  have hr : rank (F.FieldK n) = d - 1 := by
    unfold rank
    rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfinK]
  let u : Fin (rank (F.FieldK n)) → (𝓞 (F.FieldK n))ˣ := fun c ↦
    F.etaUnit hn_rt ⟨c.1, by omega⟩
  have hn_reg : 0 < regOfFamily u :=
    lt_of_lt_of_le (mul_pos hcR₁ (pow_pos hn_pos_0 _)) (hnReg n hn_nReg hn_rt).1
  let idx : ℕ := (Subgroup.closure (Set.range u) ⊔ torsion (F.FieldK n)).relIndex
    (orderUnitsSubgroup (F.orderAlpha hn_rt) ⊔ torsion (F.FieldK n))
  have hidx_pos : 0 < idx := (F.exists_unit_exponents hn_rt hsol hn_reg).1
  have hidx_ne : (idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hidx_pos.ne'
  let M : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := F.typeSubmatrix n j
  let w : Fin (d - 1) → ℝ := fun c ↦ (b c : ℝ) / (idx : ℝ)
  let ρ : Fin (d - 1) → ℝ := fun r ↦
    Real.log |F.betaConj n x y (F.skipIdx j r)| -
      (Real.log |(y : ℝ)| + Real.log |F.eta n (F.skipIdx j r) j|)
  have hMw : M.mulVec w = fun r ↦
      Real.log |(y : ℝ)| + Real.log |F.eta n (F.skipIdx j r) j| + ρ r := by
    ext r
    simp only [M, w, ρ, Matrix.mulVec, dotProduct, typeSubmatrix_def, Matrix.of_apply]
    rw [hb (F.skipIdx j r)]
    have hsum : ∑ c : Fin (d - 1),
        Real.log |F.eta n (F.skipIdx j r) ⟨c.1, by omega⟩| * ((b c : ℝ) / (idx : ℝ)) =
        ∑ c : Fin (d - 1),
        ((b c : ℝ) / (idx : ℝ)) * Real.log |F.eta n (F.skipIdx j r) ⟨c.1, by omega⟩| :=
      Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    rw [hsum]
    ring
  have hρ_le : ∀ r : Fin (d - 1), |ρ r| ≤ C₈ / (F.gammaEps j) ^ n := by
    intro r
    exact hn₈ n hn_n₈ hsol hy2 hj (F.skipIdx j r) (F.skipIdx_ne j r)
  have hM_ent : ∀ r c : Fin (d - 1), |M r c| ≤ Bmax * (n : ℝ) := by
    intro r c
    let p : Fin d × Fin d := (F.skipIdx j r, ⟨c.1, by omega⟩)
    have h1 := hnEnt p n ((Finset.le_sup (Finset.mem_univ p)).trans hn_Nent)
    dsimp only at h1
    have hc_le : cEnt p ≤ Bmax := by
      have := Finset.le_sup' cEnt (Finset.mem_univ p)
      dsimp [Bmax]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hc_le hn_nonneg)
  -- For each `k : Fin (d - 1)`, Cramer's rule gives `M.det * w k = u_k * log|y| + v_k + err_k`
  have hcramer_k : ∀ k : Fin (d - 1),
      |M.det * w k - (F.cramerCoeffU n j k * Real.log |(y : ℝ)| + F.cramerCoeffV n j k)| ≤
        C * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n := by
    intro k
    have hcr : (M.updateCol k (M.mulVec w)).det = M.det * w k := by
      have hmul : M.mulVec w = fun r : Fin (d - 1) ↦ ∑ c : Fin (d - 1), w c • M r c := by
        ext r
        simp [Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]
      rw [hmul, Matrix.det_updateCol_sum]
      simp [smul_eq_mul, mul_comm]
    have hsplit_col : (M.updateCol k (M.mulVec w)).det =
        F.cramerCoeffU n j k * Real.log |(y : ℝ)| + F.cramerCoeffV n j k +
          (M.updateCol k ρ).det := by
      have hvec : M.mulVec w =
          (Real.log |(y : ℝ)| • (fun _ : Fin (d - 1) ↦ (1 : ℝ))) +
            ((fun r ↦ Real.log |F.eta n (F.skipIdx j r) j|) + ρ) := by
        ext r
        rw [hMw]
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hvec, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
        Matrix.det_updateCol_add]
      dsimp [cramerCoeffU, cramerCoeffV, M]
      ring
    have herr_le : |(M.updateCol k ρ).det| ≤ C * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n := by
      have hρ_bound_nonneg : 0 ≤ C₈ / (F.gammaEps j) ^ n :=
        div_nonneg hC₈.le (pow_nonneg (zero_le_one.trans (F.one_lt_gammaEps j).le) _)
      have h1 := abs_det_updateCol_le M k ρ hρ_bound_nonneg
        (fun r c _ ↦ hM_ent r c) hρ_le
      have hd_sub : d - 1 - 1 = d - 2 := by omega
      rw [hd_sub, mul_pow] at h1
      calc |(M.updateCol k ρ).det|
          ≤ ((d - 1).factorial : ℝ) * (Bmax ^ (d - 2) * (n : ℝ) ^ (d - 2)) *
              (C₈ / (F.gammaEps j) ^ n) := h1
        _ = C * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n := by
            dsimp [C]; ring
    have hdiff : M.det * w k - (F.cramerCoeffU n j k * Real.log |(y : ℝ)| + F.cramerCoeffV n j k) =
        (M.updateCol k ρ).det := by
      linarith
    rw [hdiff]
    exact herr_le
  -- Combine linearly over `lam0` and `lam`
  dsimp only
  let bLin : ℤ := lam0 * (idx : ℤ) + ∑ k : Fin (d - 1), lam k * b k
  let uLin : ℝ := ∑ k : Fin (d - 1), (lam k : ℝ) * F.cramerCoeffU n j k
  let vLin : ℝ := (lam0 : ℝ) * M.det + ∑ k : Fin (d - 1), (lam k : ℝ) * F.cramerCoeffV n j k
  have hlin_id : M.det * ((bLin : ℝ) / (idx : ℝ)) - (uLin * Real.log |(y : ℝ)| + vLin) =
      ∑ k : Fin (d - 1), (lam k : ℝ) *
        (M.det * w k - (F.cramerCoeffU n j k * Real.log |(y : ℝ)| + F.cramerCoeffV n j k)) := by
    have hbLin_div : (bLin : ℝ) / (idx : ℝ) =
        (lam0 : ℝ) + ∑ k : Fin (d - 1), (lam k : ℝ) * w k := by
      dsimp [bLin, w]
      push_cast
      rw [add_div, mul_div_cancel_right₀ _ hidx_ne, Finset.sum_div]
      refine congrArg ((lam0 : ℝ) + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      ring
    rw [hbLin_div]
    dsimp [uLin, vLin]
    rw [mul_add, Finset.mul_sum, Finset.sum_mul]
    have hsum1 :
        ∑ k : Fin (d - 1), (lam k : ℝ) *
          (M.det * w k - (F.cramerCoeffU n j k * Real.log |(y : ℝ)| + F.cramerCoeffV n j k)) =
        ∑ k : Fin (d - 1),
          (M.det * ((lam k : ℝ) * w k) -
            (lam k : ℝ) * F.cramerCoeffU n j k * Real.log |(y : ℝ)| -
            (lam k : ℝ) * F.cramerCoeffV n j k) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum2 :
        ∑ k : Fin (d - 1),
          (M.det * ((lam k : ℝ) * w k) -
            (lam k : ℝ) * F.cramerCoeffU n j k * Real.log |(y : ℝ)| -
            (lam k : ℝ) * F.cramerCoeffV n j k) =
        (∑ k : Fin (d - 1), M.det * ((lam k : ℝ) * w k)) -
          (∑ k : Fin (d - 1), (lam k : ℝ) * F.cramerCoeffU n j k * Real.log |(y : ℝ)|) -
          (∑ k : Fin (d - 1), (lam k : ℝ) * F.cramerCoeffV n j k) := by
      simp only [Finset.sum_sub_distrib]
    linarith
  rw [hlin_id]
  calc |∑ k : Fin (d - 1), (lam k : ℝ) *
          (M.det * w k - (F.cramerCoeffU n j k * Real.log |(y : ℝ)| + F.cramerCoeffV n j k))|
      ≤ ∑ k : Fin (d - 1), |(lam k : ℝ) *
          (M.det * w k - (F.cramerCoeffU n j k * Real.log |(y : ℝ)| + F.cramerCoeffV n j k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (d - 1), |(lam k : ℝ)| * (C * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hcramer_k k) (abs_nonneg _)
    _ = (∑ k : Fin (d - 1), |(lam k : ℝ)|) * C * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n := by
        rw [← Finset.sum_mul]
        ring

/-- Upper bound on the unit exponent ratios $|b_k| / I_n = O(\log|y| + 1)$ from Cramer's rule
and Lemma 6 (`lem:etamatrixdet`). -/
theorem unit_exponent_div_index_upper :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (hn : F.rootThreshold ≤ n),
      ∀ {x y : ℤ}, |thueSplitEval d F.G n x y| = 1 → 2 ≤ |y| →
      ∀ {j : Fin d}, F.IsSolutionType n x y j →
      ∀ (b : Fin (d - 1) → ℤ),
        (have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
         have hr : rank (F.FieldK n) = d - 1 := by
           have hfin := (F.finrank_and_isTotallyReal_fieldK hn).1
           have htot := (F.finrank_and_isTotallyReal_fieldK hn).2
           unfold rank
           rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfin]
         let u : Fin (rank (F.FieldK n)) → (𝓞 (F.FieldK n))ˣ := fun c ↦
           F.etaUnit hn ⟨c.1, by omega⟩
         let idx : ℕ := (Subgroup.closure (Set.range u) ⊔ torsion (F.FieldK n)).relIndex
           (orderUnitsSubgroup (F.orderAlpha hn) ⊔ torsion (F.FieldK n))
         (∀ i : Fin d, Real.log |F.betaConj n x y i| =
           ∑ c : Fin (d - 1), ((b c : ℝ) / (idx : ℝ)) * Real.log |F.eta n i ⟨c.1, by omega⟩|) →
         ∀ k : Fin (d - 1),
           |(b k : ℝ)| / (idx : ℝ) ≤ C * (Real.log |(y : ℝ)| + 1)) := by
  have hd := F.hd
  have hnePair : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨Ccr, hCcr, nCr, hnCr⟩ := F.cramer_lincomb_bound
  obtain ⟨⟨_, _, _, _⟩, ⟨cDet, hcDet, nDet, hnDet⟩⟩ :=
    F.lem_etamatrixdet (by omega : 1 ≤ d - 1) le_rfl
  obtain ⟨cR₁, _, _, nReg, hcR₁, _, _, hnReg⟩ := F.lem_regNindex
  choose cEnt hcEnt nEnt hnEnt using fun p : Fin d × Fin d ↦ F.log_abs_eta_isBigO p.1 p.2
  let Bmax : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty cEnt
  have hBmax_pos : 0 < Bmax := by
    obtain ⟨p, hp⟩ := Finset.univ_nonempty (α := Fin d × Fin d)
    have h1 := hcEnt p
    have h2 := Finset.le_sup' cEnt hp
    dsimp [Bmax]; linarith
  let Nent : ℕ := Finset.univ.sup nEnt
  let Cu : ℝ := ((d - 1).factorial : ℝ) * Bmax ^ (d - 2)
  let Cv : ℝ := ((d - 1).factorial : ℝ) * Bmax ^ (d - 1)
  let C : ℝ := (Cu + Cv + Ccr) / cDet
  refine ⟨C, by positivity, max (max (max (max F.rootThreshold nCr) nDet) nReg) (max Nent 1),
    fun n hn hn_rt x y hsol hy2 j hj b hb k ↦ ?_⟩
  have hn_nCr : nCr ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_of_max_le_left hn)))
  have hn_nDet : nDet ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_nReg : nReg ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn_Nent : Nent ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn_1 : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn_rt⟩
  have hfinK := (F.finrank_and_isTotallyReal_fieldK hn_rt).1
  have htotK := (F.finrank_and_isTotallyReal_fieldK hn_rt).2
  have hr : rank (F.FieldK n) = d - 1 := by
    unfold rank
    rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfinK]
  let u : Fin (rank (F.FieldK n)) → (𝓞 (F.FieldK n))ˣ := fun c ↦
    F.etaUnit hn_rt ⟨c.1, by omega⟩
  have hn_reg : 0 < regOfFamily u :=
    lt_of_lt_of_le (mul_pos hcR₁ (pow_pos hn_pos _)) (hnReg n hn_nReg hn_rt).1
  let idx : ℕ := (Subgroup.closure (Set.range u) ⊔ torsion (F.FieldK n)).relIndex
    (orderUnitsSubgroup (F.orderAlpha hn_rt) ⊔ torsion (F.FieldK n))
  have hidx_pos : 0 < idx := (F.exists_unit_exponents hn_rt hsol hn_reg).1
  have hidx_real_pos : (0 : ℝ) < (idx : ℝ) := Nat.cast_pos.mpr hidx_pos
  classical
  let e_k : Fin (d - 1) → ℤ := Pi.single k (1 : ℤ)
  have hcr := hnCr n hn_nCr hn_rt hsol hy2 hj b hb 0 e_k
  dsimp only at hcr
  have hsum_lam : ∑ i : Fin (d - 1), |(e_k i : ℝ)| = 1 := by
    rw [Finset.sum_eq_single k]
    · simp [e_k]
    · intro i _ hi; simp [e_k, hi]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hb_eq : (0 : ℤ) * (idx : ℤ) + ∑ i : Fin (d - 1), e_k i * b i = b k := by
    rw [zero_mul, zero_add, Finset.sum_eq_single k]
    · simp [e_k]
    · intro i _ hi; simp [e_k, hi]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hu_eq : ∑ i : Fin (d - 1), (e_k i : ℝ) * F.cramerCoeffU n j i =
      F.cramerCoeffU n j k := by
    rw [Finset.sum_eq_single k]
    · simp [e_k]
    · intro i _ hi; simp [e_k, hi]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hv_eq : ((0 : ℤ) : ℝ) * (F.typeSubmatrix n j).det +
      ∑ i : Fin (d - 1), (e_k i : ℝ) * F.cramerCoeffV n j i =
      F.cramerCoeffV n j k := by
    rw [Int.cast_zero, zero_mul, zero_add, Finset.sum_eq_single k]
    · simp [e_k]
    · intro i _ hi; simp [e_k, hi]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hsum_lam, hb_eq, hu_eq, hv_eq, one_mul] at hcr
  have hM_ent : ∀ r c : Fin (d - 1), |F.typeSubmatrix n j r c| ≤ Bmax * (n : ℝ) := by
    intro r c
    let p : Fin d × Fin d := (F.skipIdx j r, ⟨c.1, by omega⟩)
    have h1 := hnEnt p n ((Finset.le_sup (Finset.mem_univ p)).trans hn_Nent)
    dsimp only at h1
    have hc_le : cEnt p ≤ Bmax := by
      have := Finset.le_sup' cEnt (Finset.mem_univ p)
      dsimp [Bmax]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hc_le hn_pos.le)
  have hu_bound : |F.cramerCoeffU n j k| ≤ Cu * (n : ℝ) ^ (d - 2) := by
    have h1 := abs_det_updateCol_le (F.typeSubmatrix n j) k
      (fun _ ↦ 1) zero_le_one
      (fun r c _ ↦ hM_ent r c) (fun _ ↦ by norm_num)
    have hd_sub : d - 1 - 1 = d - 2 := by omega
    rw [hd_sub, mul_pow, mul_one] at h1
    calc |F.cramerCoeffU n j k|
        ≤ ((d - 1).factorial : ℝ) * (Bmax ^ (d - 2) * (n : ℝ) ^ (d - 2)) := h1
      _ = Cu * (n : ℝ) ^ (d - 2) := by dsimp [Cu]; ring
  have hv_bound : |F.cramerCoeffV n j k| ≤ Cv * (n : ℝ) ^ (d - 1) := by
    have h1 := abs_det_updateCol_le (F.typeSubmatrix n j) k
      (fun r ↦ Real.log |F.eta n (F.skipIdx j r) j|)
      (mul_nonneg hBmax_pos.le hn_pos.le)
      (fun r c _ ↦ hM_ent r c) (fun r ↦ by
        let p : Fin d × Fin d := (F.skipIdx j r, j)
        have h2 := hnEnt p n ((Finset.le_sup (Finset.mem_univ p)).trans hn_Nent)
        dsimp only at h2
        have hc_le : cEnt p ≤ Bmax := by
          have := Finset.le_sup' cEnt (Finset.mem_univ p)
          dsimp [Bmax]; linarith
        exact h2.trans (mul_le_mul_of_nonneg_right hc_le hn_pos.le))
    have hd_sub : d - 1 - 1 = d - 2 := by omega
    rw [hd_sub, mul_pow] at h1
    have hpow_comb : (n : ℝ) ^ (d - 2) * (n : ℝ) = (n : ℝ) ^ (d - 1) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ', mul_comm]
    calc |F.cramerCoeffV n j k|
        ≤ ((d - 1).factorial : ℝ) * (Bmax ^ (d - 2) * (n : ℝ) ^ (d - 2)) *
            (Bmax * (n : ℝ)) := h1
      _ = Cv * ((n : ℝ) ^ (d - 2) * (n : ℝ)) := by
          dsimp [Cv]
          rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
          ring
      _ = Cv * (n : ℝ) ^ (d - 1) := by rw [hpow_comb]
  have herr_le : Ccr * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n ≤ Ccr * (n : ℝ) ^ (d - 1) := by
    have hγ1 : (1 : ℝ) ≤ (F.gammaEps j) ^ n := one_le_pow₀ (F.one_lt_gammaEps j).le
    have hnpow : (n : ℝ) ^ (d - 2) ≤ (n : ℝ) ^ (d - 1) :=
      pow_le_pow_right₀ hn_ge1 (by omega)
    calc Ccr * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n
        ≤ Ccr * (n : ℝ) ^ (d - 2) / 1 := by gcongr
      _ = Ccr * (n : ℝ) ^ (d - 2) := div_one _
      _ ≤ Ccr * (n : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_left hnpow hCcr.le
  have hy_ge2 : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy2
  have hlogy_nonneg : 0 ≤ Real.log |(y : ℝ)| := Real.log_nonneg (by linarith)
  have hnpow_le : (n : ℝ) ^ (d - 2) ≤ (n : ℝ) ^ (d - 1) := pow_le_pow_right₀ hn_ge1 (by omega)
  have hdet_ge : cDet * (n : ℝ) ^ (d - 1) ≤ |(F.typeSubmatrix n j).det| := by
    rw [F.abs_det_typeSubmatrix_eq hn_rt j]
    have h1 := hnDet n hn_nDet
    simpa using h1
  have hdet_pos : 0 < |(F.typeSubmatrix n j).det| :=
    lt_of_lt_of_le (mul_pos hcDet (pow_pos hn_pos _)) hdet_ge
  have hprod_le : (cDet * (n : ℝ) ^ (d - 1)) * (|(b k : ℝ)| / (idx : ℝ)) ≤
      (Cu + Cv + Ccr) * (n : ℝ) ^ (d - 1) * (Real.log |(y : ℝ)| + 1) := by
    have htri : |(F.typeSubmatrix n j).det * ((b k : ℝ) / (idx : ℝ))| ≤
        |(F.cramerCoeffU n j k * Real.log |(y : ℝ)|)| + |F.cramerCoeffV n j k| +
          Ccr * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n := by
      have h1 := abs_sub_abs_le_abs_sub
        ((F.typeSubmatrix n j).det * ((b k : ℝ) / (idx : ℝ)))
        (F.cramerCoeffU n j k * Real.log |(y : ℝ)| + F.cramerCoeffV n j k)
      have h2 := abs_add_le (F.cramerCoeffU n j k * Real.log |(y : ℝ)|) (F.cramerCoeffV n j k)
      linarith
    rw [abs_mul, abs_div, abs_of_pos hidx_real_pos, abs_mul,
      abs_of_nonneg hlogy_nonneg] at htri
    calc (cDet * (n : ℝ) ^ (d - 1)) * (|(b k : ℝ)| / (idx : ℝ))
        ≤ |(F.typeSubmatrix n j).det| * (|(b k : ℝ)| / (idx : ℝ)) :=
          mul_le_mul_of_nonneg_right hdet_ge (by positivity)
      _ ≤ |F.cramerCoeffU n j k| * Real.log |(y : ℝ)| + |F.cramerCoeffV n j k| +
            Ccr * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n := htri
      _ ≤ (Cu * (n : ℝ) ^ (d - 1)) * Real.log |(y : ℝ)| + Cv * (n : ℝ) ^ (d - 1) +
            Ccr * (n : ℝ) ^ (d - 1) := by
          have hu1 : |F.cramerCoeffU n j k| ≤ Cu * (n : ℝ) ^ (d - 1) :=
            hu_bound.trans (mul_le_mul_of_nonneg_left hnpow_le (by positivity))
          nlinarith
      _ ≤ (Cu + Cv + Ccr) * (n : ℝ) ^ (d - 1) * (Real.log |(y : ℝ)| + 1) := by
          have hnp : 0 ≤ (n : ℝ) ^ (d - 1) := pow_nonneg hn_pos.le _
          have hCu_nonneg : 0 ≤ Cu := by positivity
          have hCv_nonneg : 0 ≤ Cv := by positivity
          have hextra : 0 ≤ (Cv + Ccr) * (n : ℝ) ^ (d - 1) * Real.log |(y : ℝ)| :=
            mul_nonneg (mul_nonneg (by linarith [hCcr.le]) hnp) hlogy_nonneg
          linarith [show (Cu + Cv + Ccr) * (n : ℝ) ^ (d - 1) * (Real.log |(y : ℝ)| + 1) =
            (Cu * (n : ℝ) ^ (d - 1)) * Real.log |(y : ℝ)| + Cv * (n : ℝ) ^ (d - 1) +
              Ccr * (n : ℝ) ^ (d - 1) + (Cv + Ccr) * (n : ℝ) ^ (d - 1) * Real.log |(y : ℝ)| +
              Cu * (n : ℝ) ^ (d - 1) by ring, mul_nonneg hCu_nonneg hnp]
  have hnp_pos : 0 < (n : ℝ) ^ (d - 1) := pow_pos hn_pos _
  have hcancel : cDet * (|(b k : ℝ)| / (idx : ℝ)) ≤
      (Cu + Cv + Ccr) * (Real.log |(y : ℝ)| + 1) := by
    have h1 : (cDet * (|(b k : ℝ)| / (idx : ℝ))) * (n : ℝ) ^ (d - 1) ≤
        ((Cu + Cv + Ccr) * (Real.log |(y : ℝ)| + 1)) * (n : ℝ) ^ (d - 1) := by
      linarith
    exact le_of_mul_le_mul_right h1 hnp_pos
  dsimp [C]
  rw [div_mul_eq_mul_div, le_div_iff₀ hcDet, mul_comm]
  exact hcancel

/-! ### Logarithmic Difference Asymptotics (Equations `eq:ld_ld-1approx` and `eq:li-l1approx`) -/

/-- First-order logarithmic expansion: $|\log|1 + x| - x| \le 2 x^2$ for $|x| \le 1/2$. -/
private theorem log_one_add_sub_self_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log |1 + x| - x| ≤ 2 * x ^ 2 := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
  have hpos : 0 < 1 + x := by linarith
  rw [abs_of_pos hpos]
  have hub : Real.log (1 + x) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hlb : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
    have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr hpos
    have h1 : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h1
    have hdiff : x - (1 - (1 + x)⁻¹) = x ^ 2 / (1 + x) := by
      field_simp [hpos.ne']
      ring
    have hdiv_le : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg x]
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Combined first-order difference expansion: if $|x|, |y| \le 1/2$, then
$|\log|1 + x| - \log|1 + y| - (x - y)| \le 2(x^2 + y^2)$. -/
theorem log_one_add_sub_log_one_add_le {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |(Real.log |1 + x| - Real.log |1 + y|) - (x - y)| ≤ 2 * (x ^ 2 + y ^ 2) := by
  have hx1 := log_one_add_sub_self_le hx
  have hy1 := log_one_add_sub_self_le hy
  have heq : (Real.log |1 + x| - Real.log |1 + y|) - (x - y) =
      (Real.log |1 + x| - x) - (Real.log |1 + y| - y) := by ring
  rw [heq]
  calc |(Real.log |1 + x| - x) - (Real.log |1 + y| - y)|
      ≤ |Real.log |1 + x| - x| + |Real.log |1 + y| - y| := abs_sub _ _
    _ ≤ 2 * x ^ 2 + 2 * y ^ 2 := add_le_add hx1 hy1
    _ = 2 * (x ^ 2 + y ^ 2) := by ring

private theorem isLittleOSeq_add {f₁ f₂ g : ℕ → ℝ}
    (h₁ : IsLittleOSeq f₁ g) (h₂ : IsLittleOSeq f₂ g) :
    IsLittleOSeq (fun n ↦ f₁ n + f₂ n) g := by
  intro ε hε
  obtain ⟨n₁, hn₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨n₂, hn₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
  dsimp only
  have h1 := hn₁ n (le_of_max_le_left hn)
  have h2 := hn₂ n (le_of_max_le_right hn)
  calc |f₁ n + f₂ n| ≤ |f₁ n| + |f₂ n| := abs_add_le _ _
    _ ≤ (ε / 2) * |g n| + (ε / 2) * |g n| := add_le_add h1 h2
    _ = ε * |g n| := by ring

/-- Two-term expansion of $\alpha^{(d-1)}(n)$:
$\alpha^{(d-1)}(n) = g \gamma^n (1 + \frac{h_{d-1}}{g} (\delta_{d-1}/\gamma)^n +
o(|\delta_{d-1}/\gamma|^n))$.
-/
theorem approxRoot_last_twoTerm :
    ∃ eps : ℕ → ℝ,
      IsLittleOSeq eps (fun n ↦ (|F.δLast| / F.topRoot) ^ n) ∧
      ∀ n ≥ F.rootThreshold,
        F.approxRoot n ⟨d - 1, by have := F.hd; omega⟩ =
          F.topCoeff * F.topRoot ^ n *
            (1 + (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n + eps n) := by
  have hd := F.hd
  let iLast : Fin d := ⟨d - 1, by omega⟩
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hg_ne : F.topCoeff ≠ 0 := F.topCoeff_ne_zero
  have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
  have hδ_ne : F.δLast ≠ 0 := abs_pos.mp hδ_pos
  obtain ⟨_, _, _, _, hcases⟩ := F.twoTermLast
  rcases hcases with ⟨hδ0, _, _⟩ | ⟨_, _, ρ, hρ0, hρδ, hremG⟩
  · exact absurd hδ0 hδ_ne
  obtain ⟨rα, ⟨cr, hcr, nr, hnr⟩, happrox⟩ := F.lem_rootapprox iLast
  obtain ⟨cD, hcD, nD, hnD⟩ := F.abs_diffProd_isBigOmega iLast
  let eps : ℕ → ℝ := fun n ↦
    (F.approxRoot n iLast - (F.topCoeff * F.topRoot ^ n + F.hLast * F.δLast ^ n)) /
      (F.topCoeff * F.topRoot ^ n)
  refine ⟨eps, ?_, fun n hn ↦ ?_⟩
  · -- Show `eps n = o((|δ_{d-1}| / γ)^n)`
    have h1 : IsLittleOSeq
        (fun n ↦ ((F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.hLast * F.δLast ^ n) /
          (F.topCoeff * F.topRoot ^ n))
        (fun n ↦ (|F.δLast| / F.topRoot) ^ n) := by
      intro ε hε
      obtain ⟨cG, hcG, nG, hnG⟩ := hremG
      have hρ_lt : ρ / F.topRoot < |F.δLast| / F.topRoot :=
        div_lt_div_of_pos_right hρδ hγ_pos
      obtain ⟨n₁, hn₁⟩ := isLittleOSeq_pow_of_lt (div_nonneg hρ0 hγ_pos.le) hρ_lt
        (ε * |F.topCoeff| / cG) (by positivity)
      refine ⟨max nG n₁, fun n hn ↦ ?_⟩
      dsimp only
      have hG := hnG n (le_of_max_le_left hn)
      have hpow := hn₁ n (le_of_max_le_right hn)
      dsimp only at hG hpow
      rw [abs_of_nonneg (pow_nonneg (div_nonneg hρ0 hγ_pos.le) n),
        abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n)] at hpow
      rw [abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos,
        abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n),
        div_le_iff₀ (by positivity)]
      calc |(F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.hLast * F.δLast ^ n|
          ≤ cG * ρ ^ n := hG
        _ = cG * F.topRoot ^ n * (ρ / F.topRoot) ^ n := by
            rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hγ_pos n).ne']
        _ ≤ cG * F.topRoot ^ n * ((ε * |F.topCoeff| / cG) * (|F.δLast| / F.topRoot) ^ n) := by
            gcongr
        _ = ε * (|F.δLast| / F.topRoot) ^ n * (|F.topCoeff| * F.topRoot ^ n) := by
            field_simp [hcG.ne']
    have h2 : IsLittleOSeq
        (fun n ↦ (F.approxRoot n iLast - (F.G iLast n : ℝ)) / (F.topCoeff * F.topRoot ^ n))
        (fun n ↦ (|F.δLast| / F.topRoot) ^ n) := by
      have hγe_pos : 0 < F.gammaEps iLast := F.gammaEps_pos iLast
      have hbase_lt : (F.topRoot * F.gammaEps iLast)⁻¹ < |F.δLast| / F.topRoot := by
        have hγe_ge : F.topRoot ^ 2 * |F.δLast| ≤ F.gammaEps iLast := by
          rw [gammaEps_def, ite_eq_right_iff.mpr (by dsimp [iLast]; omega)]
          have hpow : F.topRoot ^ 2 ≤ F.topRoot ^ (d - 2) :=
            pow_le_pow_right₀ F.one_le_anteRoot_and_one_lt_topRoot.2.le (by omega)
          exact mul_le_mul_of_nonneg_right hpow hδ_pos.le
        rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hγ_pos]
        have hsq : 1 < (F.topRoot * |F.δLast|) ^ 2 := by
          have h1 := F.one_lt_topRoot_mul_abs_δLast
          nlinarith
        have hgt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
        calc 1 * F.topRoot = F.topRoot * 1 := by ring
          _ < F.topRoot * (F.topRoot * |F.δLast|) ^ 2 := mul_lt_mul_of_pos_left hsq hγ_pos
          _ = |F.δLast| * (F.topRoot * (F.topRoot ^ 2 * |F.δLast|)) := by ring
          _ ≤ |F.δLast| * (F.topRoot * F.gammaEps iLast) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hγe_ge hγ_pos.le) hδ_pos.le
      intro ε hε
      obtain ⟨n₁, hn₁⟩ := isLittleOSeq_pow_of_lt (inv_nonneg.mpr (mul_pos hγ_pos hγe_pos).le)
        hbase_lt (ε * cD * |F.topCoeff| / 2) (by positivity)
      have hγe_gt1 : 1 < F.gammaEps iLast := F.one_lt_gammaEps iLast
      obtain ⟨n₂, hn₂⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / cr by positivity)
        ((inv_lt_one₀ hγe_pos).mpr hγe_gt1)
      refine ⟨max (max F.rootThreshold nr) (max (max nD n₁) n₂), fun n hn ↦ ?_⟩
      dsimp only
      have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
      have hn_nr : nr ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
      have hn_nD : nD ≤ n := le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_of_max_le_right hn))
      have hn_n1 : n₁ ≤ n := le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_of_max_le_right hn))
      have hn_n2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
      have hr_le : |rα n| ≤ 1 := by
        have h1 := hnr n hn_nr; dsimp only at h1
        have h2 : ((F.gammaEps iLast)⁻¹) ^ n ≤ 1 / cr :=
          (pow_le_pow_of_le_one (inv_nonneg.mpr hγe_pos.le)
            ((inv_lt_one₀ hγe_pos).mpr hγe_gt1).le hn_n2).trans hn₂.le
        calc |rα n| ≤ cr * ((F.gammaEps iLast)⁻¹) ^ n := h1
          _ ≤ cr * (1 / cr) := mul_le_mul_of_nonneg_left h2 hcr.le
          _ = 1 := mul_one_div_cancel hcr.ne'
      have hD_ge : cD * (F.gammaEps iLast) ^ n ≤ |(F.diffProd iLast n : ℝ)| := by
        have := hnD n hn_nD; simpa using this
      have hD_pos : 0 < |(F.diffProd iLast n : ℝ)| :=
        lt_of_lt_of_le (mul_pos hcD (pow_pos hγe_pos n)) hD_ge
      have hdiff_eq : F.approxRoot n iLast - (F.G iLast n : ℝ) =
          (1 + rα n) / (F.diffProd iLast n : ℝ) := by
        rw [happrox n hn_rt]; ring
      have hnum : |1 + rα n| ≤ 2 := by
        have := abs_add_le (1 : ℝ) (rα n); rw [abs_one] at this; linarith
      have hpow := hn₁ n hn_n1; dsimp only at hpow
      rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (mul_pos hγ_pos hγe_pos).le) n),
        abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n)] at hpow
      rw [hdiff_eq, abs_div, abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos,
        abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n)]
      calc |1 + rα n| / |(F.diffProd iLast n : ℝ)| / (|F.topCoeff| * F.topRoot ^ n)
          ≤ 2 / (cD * (F.gammaEps iLast) ^ n) / (|F.topCoeff| * F.topRoot ^ n) := by gcongr
        _ = (2 / (cD * |F.topCoeff|)) * ((F.topRoot * F.gammaEps iLast)⁻¹) ^ n := by
            rw [inv_pow, mul_pow]; field_simp [hcD.ne', (abs_pos.mpr hg_ne).ne']
        _ ≤ (2 / (cD * |F.topCoeff|)) *
              ((ε * cD * |F.topCoeff| / 2) * (|F.δLast| / F.topRoot) ^ n) := by gcongr
        _ = ε * (|F.δLast| / F.topRoot) ^ n := by
            field_simp [hcD.ne', (abs_pos.mpr hg_ne).ne']
    have heq : eps = fun n ↦
        ((F.G iLast n : ℝ) - F.topCoeff * F.topRoot ^ n - F.hLast * F.δLast ^ n) /
          (F.topCoeff * F.topRoot ^ n) +
        (F.approxRoot n iLast - (F.G iLast n : ℝ)) / (F.topCoeff * F.topRoot ^ n) := by
      ext n; dsimp [eps]; ring
    rw [heq]
    exact isLittleOSeq_add h1 h2
  · dsimp [eps]
    have hden : F.topCoeff * F.topRoot ^ n ≠ 0 := mul_ne_zero hg_ne (pow_pos hγ_pos n).ne'
    rw [div_pow]
    field_simp [hden]
    ring

/-- Expansion of $\alpha^{(d-2)}(n) = g \gamma^n (1 + o(|\delta_{d-1}/\gamma|^n))$. -/
theorem approxRoot_penult_twoTerm :
    ∃ eps : ℕ → ℝ,
      IsLittleOSeq eps (fun n ↦ (|F.δLast| / F.topRoot) ^ n) ∧
      ∀ n ≥ F.rootThreshold,
        F.approxRoot n ⟨d - 2, by have := F.hd; omega⟩ =
          F.topCoeff * F.topRoot ^ n * (1 + eps n) := by
  have hd := F.hd
  let iPen : Fin d := ⟨d - 2, by omega⟩
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hg_ne : F.topCoeff ≠ 0 := F.topCoeff_ne_zero
  have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
  obtain ⟨_, _, _, _, hcases⟩ := F.twoTermPenult
  obtain ⟨rα, ⟨cr, hcr, nr, hnr⟩, happrox⟩ := F.lem_rootapprox iPen
  obtain ⟨cD, hcD, nD, hnD⟩ := F.abs_diffProd_isBigOmega iPen
  let eps : ℕ → ℝ := fun n ↦
    (F.approxRoot n iPen - F.topCoeff * F.topRoot ^ n) / (F.topCoeff * F.topRoot ^ n)
  refine ⟨eps, ?_, fun n hn ↦ ?_⟩
  · have h1 : IsLittleOSeq
        (fun n ↦ ((F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n) / (F.topCoeff * F.topRoot ^ n))
        (fun n ↦ (|F.δLast| / F.topRoot) ^ n) := by
      have hγ_eq : F.γ iPen = F.topRoot := F.γ_penult_eq_last
      have hg_eq : F.g iPen = F.topCoeff := F.g_penult_eq_last
      rcases hcases with ⟨_, _, n₀, hn₀⟩ | ⟨_, hh0, ρ, hρ0, hρδ, cG, hcG, nG, hnG⟩
      · refine fun ε _ ↦ ⟨n₀, fun n hn ↦ ?_⟩
        dsimp only
        have hG0 := hn₀ n hn
        rw [hγ_eq, hg_eq] at hG0
        rw [hG0, sub_self, zero_div, abs_zero]
        positivity
      · intro ε hε
        have hδ2_lt : |F.δPenult| / F.topRoot < |F.δLast| / F.topRoot :=
          div_lt_div_of_pos_right F.abs_δPenult_lt_abs_δLast hγ_pos
        let C₂ : ℝ := |F.hPenult| + cG
        have hC₂_pos : 0 < C₂ := by positivity
        obtain ⟨n₁, hn₁⟩ := isLittleOSeq_pow_of_lt (div_nonneg (abs_nonneg _) hγ_pos.le) hδ2_lt
          (ε * |F.topCoeff| / C₂) (by positivity)
        refine ⟨max nG n₁, fun n hn ↦ ?_⟩
        dsimp only
        have hG := hnG n (le_of_max_le_left hn); dsimp only at hG
        rw [hγ_eq, hg_eq] at hG
        have hρ_le : ρ ^ n ≤ |F.δPenult| ^ n := pow_le_pow_left₀ hρ0 hρδ.le n
        have hdiff_le : |(F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n| ≤
            C₂ * |F.δPenult| ^ n := by
          have heq : (F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n =
              ((F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n - F.hPenult * F.δPenult ^ n) +
              F.hPenult * F.δPenult ^ n := by ring
          rw [heq]
          have htri := abs_add_le
            ((F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n - F.hPenult * F.δPenult ^ n)
            (F.hPenult * F.δPenult ^ n)
          rw [abs_mul, abs_pow] at htri
          dsimp [C₂]; nlinarith
        have hpow := hn₁ n (le_of_max_le_right hn); dsimp only at hpow
        rw [abs_of_nonneg (pow_nonneg (div_nonneg (abs_nonneg _) hγ_pos.le) n),
          abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n)] at hpow
        rw [abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos,
          abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n),
          div_le_iff₀ (by positivity)]
        calc |(F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n|
            ≤ C₂ * |F.δPenult| ^ n := hdiff_le
          _ = C₂ * F.topRoot ^ n * (|F.δPenult| / F.topRoot) ^ n := by
              rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hγ_pos n).ne']
          _ ≤ C₂ * F.topRoot ^ n * ((ε * |F.topCoeff| / C₂) * (|F.δLast| / F.topRoot) ^ n) := by
              gcongr
          _ = ε * (|F.δLast| / F.topRoot) ^ n * (|F.topCoeff| * F.topRoot ^ n) := by
              field_simp [hC₂_pos.ne']
    have h2 : IsLittleOSeq
        (fun n ↦ (F.approxRoot n iPen - (F.G iPen n : ℝ)) / (F.topCoeff * F.topRoot ^ n))
        (fun n ↦ (|F.δLast| / F.topRoot) ^ n) := by
      have hγe_pos : 0 < F.gammaEps iPen := F.gammaEps_pos iPen
      have hbase_lt : (F.topRoot * F.gammaEps iPen)⁻¹ < |F.δLast| / F.topRoot := by
        have hγe_ge : F.topRoot ^ 2 * |F.δLast| ≤ F.gammaEps iPen := by
          rw [gammaEps_def, ite_eq_right_iff.mpr (by dsimp [iPen]; omega)]
          have hpow : F.topRoot ^ 2 ≤ F.topRoot ^ (d - 2) :=
            pow_le_pow_right₀ F.one_le_anteRoot_and_one_lt_topRoot.2.le (by omega)
          exact mul_le_mul_of_nonneg_right hpow hδ_pos.le
        rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hγ_pos]
        have hsq : 1 < (F.topRoot * |F.δLast|) ^ 2 := by
          have h1 := F.one_lt_topRoot_mul_abs_δLast
          nlinarith
        calc 1 * F.topRoot = F.topRoot * 1 := by ring
          _ < F.topRoot * (F.topRoot * |F.δLast|) ^ 2 := mul_lt_mul_of_pos_left hsq hγ_pos
          _ = |F.δLast| * (F.topRoot * (F.topRoot ^ 2 * |F.δLast|)) := by ring
          _ ≤ |F.δLast| * (F.topRoot * F.gammaEps iPen) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hγe_ge hγ_pos.le) hδ_pos.le
      intro ε hε
      obtain ⟨n₁, hn₁⟩ := isLittleOSeq_pow_of_lt (inv_nonneg.mpr (mul_pos hγ_pos hγe_pos).le)
        hbase_lt (ε * cD * |F.topCoeff| / 2) (by positivity)
      have hγe_gt1 : 1 < F.gammaEps iPen := F.one_lt_gammaEps iPen
      obtain ⟨n₂, hn₂⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / cr by positivity)
        ((inv_lt_one₀ hγe_pos).mpr hγe_gt1)
      refine ⟨max (max F.rootThreshold nr) (max (max nD n₁) n₂), fun n hn ↦ ?_⟩
      dsimp only
      have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
      have hn_nr : nr ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
      have hn_nD : nD ≤ n := le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_of_max_le_right hn))
      have hn_n1 : n₁ ≤ n := le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_of_max_le_right hn))
      have hn_n2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
      have hr_le : |rα n| ≤ 1 := by
        have h1 := hnr n hn_nr; dsimp only at h1
        have h2 : ((F.gammaEps iPen)⁻¹) ^ n ≤ 1 / cr :=
          (pow_le_pow_of_le_one (inv_nonneg.mpr hγe_pos.le)
            ((inv_lt_one₀ hγe_pos).mpr hγe_gt1).le hn_n2).trans hn₂.le
        calc |rα n| ≤ cr * ((F.gammaEps iPen)⁻¹) ^ n := h1
          _ ≤ cr * (1 / cr) := mul_le_mul_of_nonneg_left h2 hcr.le
          _ = 1 := mul_one_div_cancel hcr.ne'
      have hD_ge : cD * (F.gammaEps iPen) ^ n ≤ |(F.diffProd iPen n : ℝ)| := by
        have := hnD n hn_nD; simpa using this
      have hD_pos : 0 < |(F.diffProd iPen n : ℝ)| :=
        lt_of_lt_of_le (mul_pos hcD (pow_pos hγe_pos n)) hD_ge
      have hdiff_eq : F.approxRoot n iPen - (F.G iPen n : ℝ) =
          (1 + rα n) / (F.diffProd iPen n : ℝ) := by
        rw [happrox n hn_rt]; ring
      have hnum : |1 + rα n| ≤ 2 := by
        have := abs_add_le (1 : ℝ) (rα n); rw [abs_one] at this; linarith
      have hpow := hn₁ n hn_n1; dsimp only at hpow
      rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (mul_pos hγ_pos hγe_pos).le) n),
        abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n)] at hpow
      rw [hdiff_eq, abs_div, abs_div, abs_mul, abs_pow, abs_of_pos hγ_pos,
        abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n)]
      calc |1 + rα n| / |(F.diffProd iPen n : ℝ)| / (|F.topCoeff| * F.topRoot ^ n)
          ≤ 2 / (cD * (F.gammaEps iPen) ^ n) / (|F.topCoeff| * F.topRoot ^ n) := by gcongr
        _ = (2 / (cD * |F.topCoeff|)) * ((F.topRoot * F.gammaEps iPen)⁻¹) ^ n := by
            rw [inv_pow, mul_pow]; field_simp [hcD.ne', (abs_pos.mpr hg_ne).ne']
        _ ≤ (2 / (cD * |F.topCoeff|)) *
              ((ε * cD * |F.topCoeff| / 2) * (|F.δLast| / F.topRoot) ^ n) := by gcongr
        _ = ε * (|F.δLast| / F.topRoot) ^ n := by
            field_simp [hcD.ne', (abs_pos.mpr hg_ne).ne']
    have heq : eps = fun n ↦
        ((F.G iPen n : ℝ) - F.topCoeff * F.topRoot ^ n) / (F.topCoeff * F.topRoot ^ n) +
        (F.approxRoot n iPen - (F.G iPen n : ℝ)) / (F.topCoeff * F.topRoot ^ n) := by
      ext n; dsimp [eps]; ring
    rw [heq]
    exact isLittleOSeq_add h1 h2
  · dsimp [eps]
    have hden : F.topCoeff * F.topRoot ^ n ≠ 0 := mul_ne_zero hg_ne (pow_pos hγ_pos n).ne'
    field_simp [hden]
    ring

end SplitRecurrenceFamily

end Papers.arxiv_2406_01111
