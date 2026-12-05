module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Mahtab Yaghubi Rad,
   Alice Barthe, Vedran Dunjko, "Universal approximation of continuous functions with minimal
   quantum circuits", arXiv:2411.19152, https://arxiv.org/abs/2411.19152, DOI:
   https://doi.org/10.1103/t49h-jmty. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19152.Defs
public import Papers.arxiv_2411_19152.GQSP
public import Papers.arxiv_2411_19152.OneGate
public import Papers.arxiv_2411_19152.TunableReuploading

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Single-Qubit Fixed Re-Uploading (Lemma A2 & Theorem 1)

This module proves:

- **Lemma A2 (`le.distances`, `main.tex:801-806`)**:
  - `multiFixedCircuit_pi_basis`: exact parity identity `U^{mf}(e_k) = (-1)^{LN} U^{mf}(0)` for
    the literal `α = π` encoding.
  - `not_approx_tunable_by_literal_fixed`: public counterexample refuting literal `α = π` on
    `Cube m` (`m ≥ 1`, output error `≥ √2 / 2`).
  - `approx_tunable_by_multiFixed_halfPi`: sharp repair with `α = π / 2` on `Cube m`.
  - `approx_tunable_by_multiFixed_literal_halfCube`: sharp repair with literal `α = π` on
    `ScaledCube m (1 / 2)`.
- **Theorem 1 (`th.multivariate_fixed`, `main.tex:315-321` & `833-839`)**:
  - `multiFixedSet`, `multiFixedFamily`, `multiFixedFamily_mono`.
  - `not_universal_multiFixed_literal`: public counterexample for literal `α = π` on `Cube m`
    (`m ≥ 1`, uniform error `≥ 1 / 2` on `f(x) = x_0`).
  - `universal_multiFixed_halfPi` and `universal_multiFixed_literal_halfCube`: sharp repairs on
    `Cube m` (`α = π / 2`) and `ScaledCube m (1 / 2)` (`α = π`).
-/

public section

open scoped BigOperators ComplexConjugate Topology
open Complex

namespace Papers.arxiv_2411_19152

private lemma matProd_ones {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ) :
    matProd k (fun _ : Fin k ↦ (1 : Matrix n n ℂ)) = 1 := by
  induction k with
  | zero => exact matProd_zero _
  | succ k ih => rw [matProd_succ, ih, one_mul]

/-! ### Lemma A2: Approximating Tunable Circuits by Fixed-Encoding Circuits (`le.distances`) -/

/-- Exact parity relation for `multiFixedCircuit Real.pi` at `cubeBasis k` vs `cubeZero m`:
flipping coordinate `k` from `0` to `1` multiplies the circuit matrix by `(-1)^(L * N)`. -/
theorem multiFixedCircuit_pi_basis {m : ℕ} (L N : ℕ)
    (θ φ : Fin L → Fin m → Fin N → ℝ) (θ₀ φ₀ lam : ℝ) (k : Fin m) :
    multiFixedCircuit Real.pi L N θ φ θ₀ φ₀ lam (cubeBasis k).1 =
      ((-1 : ℂ) ^ (L * N)) • multiFixedCircuit Real.pi L N θ φ θ₀ φ₀ lam (cubeZero m).1 := by
  have hlayer : ∀ j : Fin L,
      matProd m (fun i ↦ oneGateBlock Real.pi N (θ j i) (φ j i) ((cubeBasis k).1 i)) =
        ((-1 : ℂ) ^ N) •
          matProd m (fun i ↦ oneGateBlock Real.pi N (θ j i) (φ j i) ((cubeZero m).1 i)) := by
    intro j
    have hinner : ∀ (r : ℕ) (A B : Fin r → Matrix (Fin 2) (Fin 2) ℂ) (idx : Fin r) (c : ℂ),
        (∀ i : Fin r, A i = if i = idx then c • B i else B i) →
        matProd r A = c • matProd r B := by
      intro r A B idx c hAB
      induction r with
      | zero => exact Fin.elim0 idx
      | succ r ih =>
        rw [matProd_succ, matProd_succ]
        by_cases hlast : idx = Fin.last r
        · subst hlast
          have htail : matProd r (fun i ↦ A i.castSucc) = matProd r (fun i ↦ B i.castSucc) := by
            congr 1
            funext i
            have hne : i.castSucc ≠ Fin.last r := Fin.castSucc_ne_last i
            simpa [hne] using hAB i.castSucc
          have hlast_eq : A (Fin.last r) = c • B (Fin.last r) := by simpa using hAB (Fin.last r)
          rw [hlast_eq, htail, Matrix.smul_mul]
        · obtain ⟨idx', rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
          have hlast_eq : A (Fin.last r) = B (Fin.last r) := by
            have hne : Fin.last r ≠ idx'.castSucc := (Fin.castSucc_ne_last idx').symm
            simpa [hne] using hAB (Fin.last r)
          rw [hlast_eq, ih (fun i ↦ A i.castSucc) (fun i ↦ B i.castSucc) idx' (fun i ↦ by
            simpa [Fin.castSucc_inj] using hAB i.castSucc), Matrix.mul_smul]
    refine hinner m _ _ k ((-1 : ℂ) ^ N) fun i ↦ ?_
    rw [cubeBasis_val, cubeZero_val]
    split_ifs with hik
    · exact oneGateBlock_pi_one N (θ j i) (φ j i)
    · rfl
  simp only [multiFixedCircuit_eq, hlayer]
  rw [matProd_smul, ← pow_mul, mul_comm N L, Matrix.smul_mul]

/-- Public counterexample to the literal `α = π` statement of **Lemma A2**
(`le.distances`, `main.tex:801-806`): for every `m ≥ 1`, the depth-1 tunable circuit
`rotZ ((π / 2) * x 0)` cannot be approximated on `Cube m` within output error `< √2 / 2` by ANY
`multiFixedCircuit Real.pi L' N`. -/
theorem not_approx_tunable_by_literal_fixed {m : ℕ} (hm : 0 < m) :
    let k0 : Fin m := ⟨0, hm⟩
    let w : Fin 1 → Fin m → ℝ := fun _ i ↦ if i = k0 then Real.pi / 2 else 0
    ∀ (L' N : ℕ) (θ φ : Fin L' → Fin m → Fin N → ℝ) (θ₀ φ₀ lam : ℝ),
      ∃ x : Cube m,
        Real.sqrt 2 / 2 ≤
          ‖circuitOutput (tunableCircuit 1 (fun _ ↦ 0) (fun _ ↦ 0) w 0 0 0 x.1) -
            circuitOutput (multiFixedCircuit Real.pi L' N θ φ θ₀ φ₀ lam x.1)‖ := by
  intro k0 w L' N θ φ θ₀ φ₀ lam
  let s : ℂ := (-1 : ℂ) ^ (L' * N)
  have hmf : circuitOutput (multiFixedCircuit Real.pi L' N θ φ θ₀ φ₀ lam (cubeBasis k0).1) =
      s * circuitOutput (multiFixedCircuit Real.pi L' N θ φ θ₀ φ₀ lam (cubeZero m).1) := by
    simp only [circuitOutput_eq, multiFixedCircuit_pi_basis L' N θ φ θ₀ φ₀ lam k0,
      Matrix.smul_apply, smul_eq_mul, s]
  have ht0 : circuitOutput (tunableCircuit 1 (fun _ ↦ 0) (fun _ ↦ 0) w 0 0 0 (cubeZero m).1) =
      1 := by
    simp [circuitOutput_eq, tunableCircuit_eq, matProd_succ, matProd_zero, cubeZero_val,
      rotZ_zero, rotY_zero]
  have ht1 : circuitOutput (tunableCircuit 1 (fun _ ↦ 0) (fun _ ↦ 0) w 0 0 0 (cubeBasis k0).1) =
      I := by
    have hsum : ∑ k : Fin m, w 0 k * (cubeBasis k0).1 k = Real.pi / 2 := by
      simp [w, cubeBasis_val]
    simp only [circuitOutput_eq, tunableCircuit_eq, matProd_succ, matProd_zero,
      rotZ_zero, rotY_zero, Matrix.one_mul, Matrix.mul_one, Fin.last_zero, hsum, rotZ_apply_00]
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have hs_norm : ‖s‖ = 1 := by simp [s]
  have hs_dist : ‖s - I‖ = Real.sqrt 2 := by
    have hs_cases : s = 1 ∨ s = -1 := by
      rcases Nat.even_or_odd (L' * N) with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; dsimp only [s]; rw [hk, ← two_mul, pow_mul]; norm_num
      · right; dsimp only [s]; rw [hk, pow_add, pow_mul]; norm_num
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num),
      Complex.sq_norm, Complex.normSq_apply]
    rcases hs_cases with h1 | hm1
    · simp [h1]; norm_num
    · simp [hm1]; norm_num
  set u := circuitOutput (multiFixedCircuit Real.pi L' N θ φ θ₀ φ₀ lam (cubeZero m).1)
  have htri : Real.sqrt 2 ≤ ‖1 - u‖ + ‖I - s * u‖ := by
    have hsplit : s - I = s * (1 - u) - (I - s * u) := by ring
    calc Real.sqrt 2
        = ‖s - I‖ := hs_dist.symm
      _ = ‖s * (1 - u) - (I - s * u)‖ := by rw [hsplit]
      _ ≤ ‖s * (1 - u)‖ + ‖I - s * u‖ := norm_sub_le _ _
      _ = ‖1 - u‖ + ‖I - s * u‖ := by rw [norm_mul, hs_norm, one_mul]
  by_cases h0 : Real.sqrt 2 / 2 ≤ ‖1 - u‖
  · exact ⟨cubeZero m, by rw [ht0]; exact h0⟩
  · exact ⟨cubeBasis k0, by rw [ht1, hmf]; linarith⟩

private lemma matProd_rotZ {m : ℕ} (a : Fin m → ℝ) :
    matProd m (fun k ↦ rotZ (a k)) = rotZ (∑ k : Fin m, a k) := by
  induction m with
  | zero => simp [matProd_zero, rotZ_zero]
  | succ m ih =>
    rw [matProd_succ, ih (fun i ↦ a i.castSucc), ← rotZ_add, Fin.sum_univ_castSucc]
    congr 1
    ring

/-- General sharp version of **Lemma A2** (`le.distances`, `main.tex:801-806`): for any encoding
frequency `α ∈ (0, π)`, any depth-`L` tunable circuit `tunableCircuit L θ φ w θ₀ φ₀ lam` can be
uniformly approximated on `Cube m` to arbitrary precision `ε > 0` (in both Frobenius norm and
output amplitude) by `multiFixedCircuit α L (2 * K)` with even inner block length `2 * K`. -/
theorem approx_tunable_by_multiFixed_general {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi)
    {m : ℕ} (L : ℕ) (θ φ : Fin L → ℝ) (w : Fin L → Fin m → ℝ) (θ₀ φ₀ lam : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (θ' φ' : Fin L → Fin m → Fin (2 * K) → ℝ) (θ₀' φ₀' lam' : ℝ),
      ∀ x : Cube m,
        frobeniusNorm (tunableCircuit L θ φ w θ₀ φ₀ lam x.1 -
          multiFixedCircuit α L (2 * K) θ' φ' θ₀' φ₀' lam' x.1) ≤ ε ∧
        ‖circuitOutput (tunableCircuit L θ φ w θ₀ φ₀ lam x.1) -
          circuitOutput (multiFixedCircuit α L (2 * K) θ' φ' θ₀' φ₀' lam' x.1)‖ ≤
          ε := by
  cases m with
  | zero =>
    have hconst : ∀ x : Cube 0,
        tunableCircuit L θ φ w θ₀ φ₀ lam x.1 = tunableCircuit L θ φ w θ₀ φ₀ lam 0 := fun x ↦ by
      congr 1
      funext k
      exact Fin.elim0 k
    obtain ⟨θ₀', φ₀', lam', hU⟩ := exists_euler_zyz_of_mem_su2
      (tunableCircuit_mem_specialUnitaryGroup L θ φ w θ₀ φ₀ lam 0)
    refine ⟨0, fun _ k ↦ Fin.elim0 k, fun _ k ↦ Fin.elim0 k, θ₀', φ₀', lam', fun x ↦ ?_⟩
    have hmf : multiFixedCircuit α L 0 (fun _ k ↦ Fin.elim0 k)
        (fun _ k ↦ Fin.elim0 k) θ₀' φ₀' lam' x.1 = rotZ θ₀' * rotY φ₀' * rotZ lam' := by
      rw [multiFixedCircuit_eq]
      have hprod1 : matProd L (fun _ : Fin L ↦ matProd 0 (fun k : Fin 0 ↦
          oneGateBlock α 0 (Fin.elim0 k) (Fin.elim0 k) (x.1 k))) = 1 := by
        simp only [matProd_zero]
        exact matProd_ones L
      rw [hprod1, Matrix.one_mul]
    rw [hconst x, hmf, ← hU, sub_self, frobeniusNorm_zero, sub_self, norm_zero]
    exact ⟨hε.le, hε.le⟩
  | succ m' =>
    let δ : ℝ := ε / ((L + 1 : ℕ) * (m' + 1 : ℕ))
    have hδ : 0 < δ := by positivity
    have hex : ∀ p : Fin L × Fin (m' + 1),
        ∃ (Lp : ℕ) (θp φp : Fin (2 * Lp + 2) → ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          frobeniusNorm (oneGateBlock α (2 * Lp + 2) θp φp s -
            rotZ (w p.1 p.2 * s)) ≤ δ :=
      fun p ↦ approx_oneGate_general hα0 hαpi (w p.1 p.2) hδ
    choose Lp θp φp hp using hex
    let Kmax : ℕ := Finset.univ.sup Lp
    let K : ℕ := Kmax + 2
    have hbuild : ∀ (j : Fin L) (k : Fin (m' + 1)),
        ∃ θjk φjk : Fin (2 * K) → ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          frobeniusNorm (oneGateBlock α (2 * K) θjk φjk s -
            (if k = Fin.last m' then rotZ (θ j) * rotY (φ j) * rotZ (w j k * s)
             else rotZ (w j k * s))) ≤ δ := by
      intro j k
      have hle : Lp (j, k) ≤ Kmax := Finset.le_sup (f := Lp) (Finset.mem_univ (j, k))
      by_cases hk : k = Fin.last m'
      · simp only [hk, ↓reduceIte]
        have hU_su2 : rotZ (θ j) * rotY (φ j) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
          mul_mem (rotZ_mem_specialUnitaryGroup _) (rotY_mem_specialUnitaryGroup _)
        obtain ⟨θu, φu, hu⟩ := oneGateBlock_two_eq_su2 α hU_su2
        obtain ⟨θc, φc, hc⟩ := oneGateBlock_append α (θp (j, k)) (φp (j, k)) θu φu
        obtain ⟨θpad, φpad, hpad⟩ :=
          oneGateBlock_pad_even α (Kmax - Lp (j, k)) θc φc
        have heq : (2 * Lp (j, k) + 2 + 2) + 2 * (Kmax - Lp (j, k)) = 2 * K := by
          dsimp [K]; omega
        let e : Fin (2 * K) ≃ Fin ((2 * Lp (j, k) + 2 + 2) + 2 * (Kmax - Lp (j, k))) :=
          finCongr heq.symm
        refine ⟨fun i ↦ θpad (e i), fun i ↦ φpad (e i), fun s hs ↦ ?_⟩
        rw [oneGateBlock_eq_matProd,
          matProd_cast heq (fun i ↦ rotZ (θpad i) * rotY (φpad i) * rotZ (α * s)),
          ← oneGateBlock_eq_matProd, hpad s, hc s, hu s, ← Matrix.mul_sub,
          frobeniusNorm_mul_left_unitary (Matrix.mem_specialUnitaryGroup_iff.mp hU_su2).1]
        simpa [hk] using hp (j, k) s hs
      · simp only [hk, ↓reduceIte]
        obtain ⟨θpad, φpad, hpad⟩ :=
          oneGateBlock_pad_even α (Kmax - Lp (j, k) + 1) (θp (j, k)) (φp (j, k))
        have heq : (2 * Lp (j, k) + 2) + 2 * (Kmax - Lp (j, k) + 1) = 2 * K := by
          dsimp [K]; omega
        let e : Fin (2 * K) ≃ Fin ((2 * Lp (j, k) + 2) + 2 * (Kmax - Lp (j, k) + 1)) :=
          finCongr heq.symm
        refine ⟨fun i ↦ θpad (e i), fun i ↦ φpad (e i), fun s hs ↦ ?_⟩
        rw [oneGateBlock_eq_matProd,
          matProd_cast heq (fun i ↦ rotZ (θpad i) * rotY (φpad i) * rotZ (α * s)),
          ← oneGateBlock_eq_matProd, hpad s]
        exact hp (j, k) s hs
    choose θ' φ' hjk using hbuild
    refine ⟨K, θ', φ', θ₀, φ₀, lam, fun x ↦ ?_⟩
    have hfrob : frobeniusNorm (tunableCircuit L θ φ w θ₀ φ₀ lam x.1 -
        multiFixedCircuit α L (2 * K) θ' φ' θ₀ φ₀ lam x.1) ≤ ε := by
      rw [tunableCircuit_eq, multiFixedCircuit_eq, ← Matrix.sub_mul,
        frobeniusNorm_mul_right_unitary (Matrix.mem_specialUnitaryGroup_iff.mp
          (mul_mem (mul_mem (rotZ_mem_specialUnitaryGroup _) (rotY_mem_specialUnitaryGroup _))
            (rotZ_mem_specialUnitaryGroup _))).1]
      have hlayer_bound : ∀ j : Fin L,
          frobeniusNorm (rotZ (θ j) * rotY (φ j) * rotZ (∑ k : Fin (m' + 1), w j k * x.1 k) -
            matProd (m' + 1) (fun k ↦ oneGateBlock α (2 * K) (θ' j k) (φ' j k)
              (x.1 k))) ≤ (m' + 1 : ℕ) * δ := by
        intro j
        let target : Fin (m' + 1) → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
          if k = Fin.last m' then rotZ (θ j) * rotY (φ j) * rotZ (w j k * x.1 k)
          else rotZ (w j k * x.1 k)
        have htarget_prod : matProd (m' + 1) target =
            rotZ (θ j) * rotY (φ j) * rotZ (∑ k : Fin (m' + 1), w j k * x.1 k) := by
          rw [matProd_succ]
          have hlast : target (Fin.last m') =
              rotZ (θ j) * rotY (φ j) * rotZ (w j (Fin.last m') * x.1 (Fin.last m')) := by
            simp [target]
          have htail : (fun i : Fin m' ↦ target i.castSucc) =
              fun i ↦ rotZ (w j i.castSucc * x.1 i.castSucc) := by
            funext i
            have hne : i.castSucc ≠ Fin.last m' := Fin.castSucc_ne_last i
            simp [target, hne]
          rw [hlast, htail, matProd_rotZ, Matrix.mul_assoc, Matrix.mul_assoc, ← rotZ_add,
            Fin.sum_univ_castSucc, add_comm, ← Matrix.mul_assoc]
        rw [← htarget_prod]
        calc frobeniusNorm (matProd (m' + 1) target -
                matProd (m' + 1) (fun k ↦
                  oneGateBlock α (2 * K) (θ' j k) (φ' j k) (x.1 k)))
            ≤ ∑ k : Fin (m' + 1),
                frobeniusNorm (target k -
                  oneGateBlock α (2 * K) (θ' j k) (φ' j k) (x.1 k)) :=
              frobeniusNorm_matProd_sub_le (m' + 1)
                (fun k ↦ by
                  dsimp [target]
                  split_ifs
                  · exact (Matrix.mem_specialUnitaryGroup_iff.mp (mul_mem (mul_mem
                      (rotZ_mem_specialUnitaryGroup _) (rotY_mem_specialUnitaryGroup _))
                      (rotZ_mem_specialUnitaryGroup _))).1
                  · exact (Matrix.mem_specialUnitaryGroup_iff.mp
                      (rotZ_mem_specialUnitaryGroup _)).1)
                (fun k ↦ (Matrix.mem_specialUnitaryGroup_iff.mp
                  (oneGateBlock_mem_specialUnitaryGroup _ _ _ _ _)).1)
          _ ≤ ∑ _k : Fin (m' + 1), δ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [frobeniusNorm_sub_comm]
              exact hjk j k (x.1 k) (x.2 k)
          _ = (m' + 1 : ℕ) * δ := by simp
      calc frobeniusNorm (matProd L (fun j ↦ rotZ (θ j) * rotY (φ j) *
              rotZ (∑ k : Fin (m' + 1), w j k * x.1 k)) -
            matProd L (fun j ↦ matProd (m' + 1) (fun k ↦
              oneGateBlock α (2 * K) (θ' j k) (φ' j k) (x.1 k))))
          ≤ ∑ j : Fin L, frobeniusNorm (rotZ (θ j) * rotY (φ j) *
              rotZ (∑ k : Fin (m' + 1), w j k * x.1 k) -
            matProd (m' + 1) (fun k ↦
              oneGateBlock α (2 * K) (θ' j k) (φ' j k) (x.1 k))) :=
            frobeniusNorm_matProd_sub_le L
              (fun j ↦ (Matrix.mem_specialUnitaryGroup_iff.mp (mul_mem (mul_mem
                (rotZ_mem_specialUnitaryGroup _) (rotY_mem_specialUnitaryGroup _))
                (rotZ_mem_specialUnitaryGroup _))).1)
              (fun j ↦ (Matrix.mem_specialUnitaryGroup_iff.mp (matProd_mem_specialUnitaryGroup
                fun k ↦ oneGateBlock_mem_specialUnitaryGroup _ _ _ _ _)).1)
        _ ≤ ∑ _j : Fin L, ((m' + 1 : ℕ) : ℝ) * δ := Finset.sum_le_sum fun j _ ↦ hlayer_bound j
        _ = (L : ℝ) * ((m' + 1 : ℕ) * δ) := by simp
        _ ≤ ((L + 1 : ℕ) : ℝ) * ((m' + 1 : ℕ) * δ) := by gcongr; exact_mod_cast Nat.le_succ L
        _ = ε := by
            dsimp only [δ]
            have hden : (((L + 1 : ℕ) : ℝ) * ((m' + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
            field_simp [hden]
    refine ⟨hfrob, ?_⟩
    rw [circuitOutput_eq, circuitOutput_eq, ← Matrix.sub_apply]
    exact (norm_apply_le_frobeniusNorm _ 0 0).trans hfrob

/-- Sharp repair (a) of **Lemma A2** (`le.distances`, `main.tex:801-806`): with encoding frequency
`α = π / 2`, any depth-`L` tunable circuit `tunableCircuit L θ φ w θ₀ φ₀ lam` can be uniformly
approximated on `Cube m` to arbitrary precision `ε > 0` (in both Frobenius norm and output
amplitude) by `multiFixedCircuit (π / 2) L (2 * K)` with even inner block length `2 * K`. -/
theorem approx_tunable_by_multiFixed_halfPi {m : ℕ} (L : ℕ)
    (θ φ : Fin L → ℝ) (w : Fin L → Fin m → ℝ) (θ₀ φ₀ lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (θ' φ' : Fin L → Fin m → Fin (2 * K) → ℝ) (θ₀' φ₀' lam' : ℝ),
      ∀ x : Cube m,
        frobeniusNorm (tunableCircuit L θ φ w θ₀ φ₀ lam x.1 -
          multiFixedCircuit (Real.pi / 2) L (2 * K) θ' φ' θ₀' φ₀' lam' x.1) ≤ ε ∧
        ‖circuitOutput (tunableCircuit L θ φ w θ₀ φ₀ lam x.1) -
          circuitOutput (multiFixedCircuit (Real.pi / 2) L (2 * K) θ' φ' θ₀' φ₀' lam' x.1)‖ ≤
          ε :=
  approx_tunable_by_multiFixed_general (by positivity) (by linarith [Real.pi_pos])
    L θ φ w θ₀ φ₀ lam hε

/-- Sharp repair (b) of **Lemma A2** (`le.distances`, `main.tex:801-806`): keeping the literal
encoding frequency `α = π`, any depth-`L` tunable circuit is uniformly approximated on the
half-cube `ScaledCube m (1 / 2)` by `multiFixedCircuit Real.pi L (2 * K)`. -/
theorem approx_tunable_by_multiFixed_literal_halfCube {m : ℕ} (L : ℕ)
    (θ φ : Fin L → ℝ) (w : Fin L → Fin m → ℝ) (θ₀ φ₀ lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (θ' φ' : Fin L → Fin m → Fin (2 * K) → ℝ) (θ₀' φ₀' lam' : ℝ),
      ∀ x : ScaledCube m (1 / 2),
        frobeniusNorm (tunableCircuit L θ φ w θ₀ φ₀ lam x.1 -
          multiFixedCircuit Real.pi L (2 * K) θ' φ' θ₀' φ₀' lam' x.1) ≤ ε ∧
        ‖circuitOutput (tunableCircuit L θ φ w θ₀ φ₀ lam x.1) -
          circuitOutput (multiFixedCircuit Real.pi L (2 * K) θ' φ' θ₀' φ₀' lam' x.1)‖ ≤ ε := by
  let wHalf : Fin L → Fin m → ℝ := fun j k ↦ w j k / 2
  obtain ⟨K, θ', φ', θ₀', φ₀', lam', h⟩ :=
    approx_tunable_by_multiFixed_halfPi L θ φ wHalf θ₀ φ₀ lam hε
  refine ⟨K, θ', φ', θ₀', φ₀', lam', fun x ↦ ?_⟩
  let y : Cube m := ⟨fun k ↦ 2 * x.1 k, fun k ↦ ⟨by linarith [(x.2 k).1], by linarith [(x.2 k).2]⟩⟩
  have hy := h y
  have ht_eq : tunableCircuit L θ φ wHalf θ₀ φ₀ lam y.1 = tunableCircuit L θ φ w θ₀ φ₀ lam x.1 := by
    simp only [tunableCircuit_eq]
    congr 2
    funext j
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [wHalf, y]
    ring
  have hmf_eq : multiFixedCircuit (Real.pi / 2) L (2 * K) θ' φ' θ₀' φ₀' lam' y.1 =
      multiFixedCircuit Real.pi L (2 * K) θ' φ' θ₀' φ₀' lam' x.1 := by
    simp only [multiFixedCircuit_eq]
    congr 2
    funext j
    congr 1
    funext k
    simp only [oneGateBlock_eq_matProd]
    congr 1
    funext n
    congr 2
    dsimp [y]
    ring
  rwa [ht_eq, hmf_eq] at hy

/-! ### Theorem 1: Multivariate Single-Qubit Fixed Re-Uploading (`th.multivariate_fixed`) -/

/-- Family of output functions `x ↦ ⟨0| U_{L,N}^{mf}(x) |0⟩` on `Cube m` with encoding
frequency `α`, outer depth `L`, and inner block depth `N` (`def.dru_multi_fixed`,
`main.tex:305-321`). -/
def multiFixedSet (α : ℝ) (m L N : ℕ) : Set (Cube m → ℂ) :=
  {h | ∃ (θ φ : Fin L → Fin m → Fin N → ℝ) (θ₀ φ₀ lam : ℝ),
    h = fun x : Cube m ↦ circuitOutput (multiFixedCircuit α L N θ φ θ₀ φ₀ lam x.1)}

/-- Membership characterization for `multiFixedSet`. -/
theorem mem_multiFixedSet_iff {α : ℝ} {m L N : ℕ} {h : Cube m → ℂ} :
    h ∈ multiFixedSet α m L N ↔
      ∃ (θ φ : Fin L → Fin m → Fin N → ℝ) (θ₀ φ₀ lam : ℝ),
        h = fun x : Cube m ↦ circuitOutput (multiFixedCircuit α L N θ φ θ₀ φ₀ lam x.1) := by rfl

/-- Monotone diagonal sequence `K ↦ multiFixedSet α m K (2 * K)` of multivariate single-qubit
fixed-encoding circuits on `Cube m`. -/
def multiFixedFamily (α : ℝ) (m K : ℕ) : Set (Cube m → ℂ) :=
  multiFixedSet α m K (2 * K)

/-- Membership characterization for `multiFixedFamily`. -/
theorem mem_multiFixedFamily_iff {α : ℝ} {m K : ℕ} {h : Cube m → ℂ} :
    h ∈ multiFixedFamily α m K ↔
      ∃ (θ φ : Fin K → Fin m → Fin (2 * K) → ℝ) (θ₀ φ₀ lam : ℝ),
        h = fun x : Cube m ↦ circuitOutput (multiFixedCircuit α K (2 * K) θ φ θ₀ φ₀ lam x.1) := by
  rfl

/-- Family of output functions `x ↦ ⟨0| U_{L,N}^{mf}(x) |0⟩` on `ScaledCube m a`. -/
def multiFixedSetScaled (α : ℝ) (m : ℕ) (a : ℝ) (L N : ℕ) : Set (ScaledCube m a → ℂ) :=
  {h | ∃ (θ φ : Fin L → Fin m → Fin N → ℝ) (θ₀ φ₀ lam : ℝ),
    h = fun x : ScaledCube m a ↦ circuitOutput (multiFixedCircuit α L N θ φ θ₀ φ₀ lam x.1)}

/-- Monotone diagonal sequence `K ↦ multiFixedSetScaled α m a K (2 * K)` on `ScaledCube m a`. -/
def multiFixedFamilyScaled (α : ℝ) (m : ℕ) (a : ℝ) (K : ℕ) : Set (ScaledCube m a → ℂ) :=
  multiFixedSetScaled α m a K (2 * K)

private lemma multiFixedCircuit_pad (α : ℝ) {m L₁ L₂ K₁ K₂ : ℕ}
    (hL : L₁ ≤ L₂) (hK : K₁ ≤ K₂)
    (θ φ : Fin L₁ → Fin m → Fin (2 * K₁) → ℝ) (θ₀ φ₀ lam : ℝ) :
    ∃ (θ' φ' : Fin L₂ → Fin m → Fin (2 * K₂) → ℝ), ∀ x : Fin m → ℝ,
      multiFixedCircuit α L₂ (2 * K₂) θ' φ' θ₀ φ₀ lam x =
        multiFixedCircuit α L₁ (2 * K₁) θ φ θ₀ φ₀ lam x := by
  have hpad_block : ∀ (j : Fin L₁) (k : Fin m),
      ∃ θjk φjk : Fin (2 * K₂) → ℝ, ∀ s : ℝ,
        oneGateBlock α (2 * K₂) θjk φjk s = oneGateBlock α (2 * K₁) (θ j k) (φ j k) s := by
    intro j k
    obtain ⟨θp, φp, hp⟩ := oneGateBlock_pad_even α (K₂ - K₁) (θ j k) (φ j k)
    have heq : 2 * K₁ + 2 * (K₂ - K₁) = 2 * K₂ := by omega
    let e : Fin (2 * K₂) ≃ Fin (2 * K₁ + 2 * (K₂ - K₁)) := finCongr heq.symm
    refine ⟨fun i ↦ θp (e i), fun i ↦ φp (e i), fun s ↦ ?_⟩
    rw [oneGateBlock_eq_matProd,
      matProd_cast heq (fun i ↦ rotZ (θp i) * rotY (φp i) * rotZ (α * s)),
      ← oneGateBlock_eq_matProd, hp s]
  choose θp φp hp using hpad_block
  have hid_block : ∃ θid φid : Fin (2 * K₂) → ℝ, ∀ s : ℝ,
      oneGateBlock α (2 * K₂) θid φid s = 1 := by
    obtain ⟨θ0, φ0, h0⟩ := oneGateBlock_pad_even α K₂ (Fin.elim0 : Fin 0 → ℝ) Fin.elim0
    have heq : 0 + 2 * K₂ = 2 * K₂ := Nat.zero_add _
    let e : Fin (2 * K₂) ≃ Fin (0 + 2 * K₂) := finCongr heq.symm
    refine ⟨fun i ↦ θ0 (e i), fun i ↦ φ0 (e i), fun s ↦ ?_⟩
    rw [oneGateBlock_eq_matProd,
      matProd_cast heq (fun i ↦ rotZ (θ0 i) * rotY (φ0 i) * rotZ (α * s)),
      ← oneGateBlock_eq_matProd, h0 s, oneGateBlock_eq_matProd, matProd_zero]
  obtain ⟨θid, φid, hid⟩ := hid_block
  let θ' : Fin L₂ → Fin m → Fin (2 * K₂) → ℝ := fun j k ↦
    if hj : j.1 < L₁ then θp ⟨j.1, hj⟩ k else θid
  let φ' : Fin L₂ → Fin m → Fin (2 * K₂) → ℝ := fun j k ↦
    if hj : j.1 < L₁ then φp ⟨j.1, hj⟩ k else φid
  refine ⟨θ', φ', fun x ↦ ?_⟩
  simp only [multiFixedCircuit_eq]
  congr 1
  have hsplit : L₁ + (L₂ - L₁) = L₂ := Nat.add_sub_of_le hL
  let eL : Fin L₂ ≃ Fin (L₁ + (L₂ - L₁)) := finCongr hsplit.symm
  have hcast := matProd_cast hsplit
    (fun j : Fin (L₁ + (L₂ - L₁)) ↦
      matProd m (fun k ↦ oneGateBlock α (2 * K₂) (θ' (eL.symm j) k) (φ' (eL.symm j) k) (x k)))
  have hrew : matProd L₂ (fun j ↦ matProd m (fun k ↦
        oneGateBlock α (2 * K₂) (θ' j k) (φ' j k) (x k))) =
      matProd (L₁ + (L₂ - L₁)) (fun j ↦ matProd m (fun k ↦
        oneGateBlock α (2 * K₂) (θ' (eL.symm j) k) (φ' (eL.symm j) k) (x k))) := by
    convert hcast using 2
    funext j
    simp [eL]
  rw [hrew, matProd_add]
  have hright1 : matProd (L₂ - L₁) (fun j : Fin (L₂ - L₁) ↦
      matProd m (fun k ↦
        oneGateBlock α (2 * K₂) (θ' (eL.symm (Fin.natAdd L₁ j)) k)
          (φ' (eL.symm (Fin.natAdd L₁ j)) k) (x k))) = 1 := by
    have hall1 : ∀ j : Fin (L₂ - L₁),
        matProd m (fun k ↦
          oneGateBlock α (2 * K₂) (θ' (eL.symm (Fin.natAdd L₁ j)) k)
            (φ' (eL.symm (Fin.natAdd L₁ j)) k) (x k)) = 1 := by
      intro j
      have hge : ¬ (eL.symm (Fin.natAdd L₁ j)).1 < L₁ := by
        simp only [eL, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        omega
      have hk1 : ∀ k : Fin m,
          oneGateBlock α (2 * K₂) (θ' (eL.symm (Fin.natAdd L₁ j)) k)
            (φ' (eL.symm (Fin.natAdd L₁ j)) k) (x k) = 1 := fun k ↦ by
        simp only [θ', φ', hge, ↓reduceDIte]
        exact hid (x k)
      simp_rw [hk1]
      exact matProd_ones m
    simp_rw [hall1]
    exact matProd_ones (L₂ - L₁)
  rw [hright1, Matrix.one_mul]
  congr 1
  funext j
  congr 1
  funext k
  have hlt : (eL.symm (Fin.castAdd (L₂ - L₁) j)).1 < L₁ := by
    simp only [eL, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
    exact j.isLt
  simp only [θ', φ', hlt, ↓reduceDIte]
  have hfin : (⟨(eL.symm (Fin.castAdd (L₂ - L₁) j)).1, hlt⟩ : Fin L₁) = j := by
    apply Fin.ext
    simp [eL]
  rw [hfin]
  exact hp j k (x k)

/-- Monotonicity of `multiFixedFamily α m K` in `K`. -/
theorem multiFixedFamily_mono (α : ℝ) (m K : ℕ) :
    multiFixedFamily α m K ⊆ multiFixedFamily α m (K + 1) := by
  rintro h ⟨θ, φ, θ₀, φ₀, lam, rfl⟩
  obtain ⟨θ', φ', h'⟩ :=
    multiFixedCircuit_pad α (Nat.le_succ K) (Nat.le_succ K) θ φ θ₀ φ₀ lam
  exact ⟨θ', φ', θ₀, φ₀, lam, funext fun x ↦ by simp [circuitOutput_eq, h' x.1]⟩

/-- Monotonicity of `multiFixedFamilyScaled α m a K` in `K`. -/
theorem multiFixedFamilyScaled_mono (α : ℝ) (m : ℕ) (a : ℝ) (K : ℕ) :
    multiFixedFamilyScaled α m a K ⊆ multiFixedFamilyScaled α m a (K + 1) := by
  rintro h ⟨θ, φ, θ₀, φ₀, lam, rfl⟩
  obtain ⟨θ', φ', h'⟩ :=
    multiFixedCircuit_pad α (Nat.le_succ K) (Nat.le_succ K) θ φ θ₀ φ₀ lam
  exact ⟨θ', φ', θ₀, φ₀, lam, funext fun x ↦ by simp [circuitOutput_eq, h' x.1]⟩

/-- Public counterexample to the literal `α = π` statement of **Theorem 1**
(`th.multivariate_fixed`, `main.tex:315-321` & `833-839`): for every `m ≥ 1`, the bounded
continuous function `f(x) = x_0` satisfies `|f(x)|² ≤ 1` on `Cube m`, yet EVERY
`multiFixedCircuit Real.pi L N` has uniform error at least `1 / 2` from `f`. -/
theorem not_universal_multiFixed_literal {m : ℕ} (hm : 0 < m) :
    let f : Cube m → ℂ := fun x ↦ (x.1 ⟨0, hm⟩ : ℂ)
    Continuous f ∧ (∀ x : Cube m, ‖f x‖ ^ 2 ≤ 1) ∧
      ∀ (L N : ℕ) (h : Cube m → ℂ), h ∈ multiFixedSet Real.pi m L N →
        ∃ x : Cube m, (1 / 2 : ℝ) ≤ ‖f x - h x‖ := by
  intro f
  let k0 : Fin m := ⟨0, hm⟩
  refine ⟨?_, ?_, ?_⟩
  · exact Complex.continuous_ofReal.comp ((continuous_apply k0).comp continuous_subtype_val)
  · intro x
    simp only [f, Complex.norm_real, Real.norm_eq_abs]
    have hx := x.2 k0
    rw [abs_of_nonneg hx.1]
    nlinarith [hx.1, hx.2]
  · rintro L N h ⟨θ, φ, θ₀, φ₀, lam, rfl⟩
    let s : ℂ := (-1 : ℂ) ^ (L * N)
    have hs_norm : ‖s‖ = 1 := by simp [s]
    have hmf : circuitOutput (multiFixedCircuit Real.pi L N θ φ θ₀ φ₀ lam (cubeBasis k0).1) =
        s * circuitOutput (multiFixedCircuit Real.pi L N θ φ θ₀ φ₀ lam (cubeZero m).1) := by
      simp only [circuitOutput_eq, multiFixedCircuit_pi_basis L N θ φ θ₀ φ₀ lam k0,
        Matrix.smul_apply, smul_eq_mul, s]
    set u := circuitOutput (multiFixedCircuit Real.pi L N θ φ θ₀ φ₀ lam (cubeZero m).1)
    have hf0 : f (cubeZero m) = 0 := by simp [f, cubeZero_val]
    have hf1 : f (cubeBasis k0) = 1 := by simp [f, k0, cubeBasis_val]
    have htri : (1 : ℝ) ≤ ‖0 - u‖ + ‖1 - s * u‖ := by
      have hsplit : (1 : ℂ) = s * (u - 0) + (1 - s * u) := by ring
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖s * (u - 0) + (1 - s * u)‖ := by rw [← hsplit]
        _ ≤ ‖s * (u - 0)‖ + ‖1 - s * u‖ := norm_add_le _ _
        _ = ‖0 - u‖ + ‖1 - s * u‖ := by rw [norm_mul, hs_norm, one_mul, norm_sub_rev]
    by_cases h0 : (1 / 2 : ℝ) ≤ ‖0 - u‖
    · refine ⟨cubeZero m, ?_⟩
      dsimp only
      rw [hf0]
      exact h0
    · refine ⟨cubeBasis k0, ?_⟩
      dsimp only
      rw [hf1, hmf]
      linarith

/-- Sharp repair (a) of **Theorem 1** (`th.multivariate_fixed`, `main.tex:315-321` & `833-839`):
with encoding frequency `α = π / 2`, the monotone family `multiFixedFamily (π / 2) m` of
single-qubit multivariate fixed-encoding circuits is uniformly universal on `Cube m` for all
continuous `f : [0, 1]^m → ℂ` with `|f(x)|² ≤ 1`. -/
theorem universal_multiFixed_halfPi (m : ℕ) :
    IsUniversalUniform (multiFixedFamily (Real.pi / 2) m)
      {f : Cube m → ℂ | Continuous f ∧ ∀ x : Cube m, ‖f x‖ ^ 2 ≤ 1} := by
  rw [isUniversalUniform_iff]
  refine ⟨multiFixedFamily_mono (Real.pi / 2) m, fun f hf ε hε ↦ ?_⟩
  have ht := isUniversalUniform_iff.mp (universal_tunable_reuploading m)
  obtain ⟨L, ht_fn, ht_mem, hft⟩ := ht.2 f hf (ε / 2) (half_pos hε)
  obtain ⟨θ, φ, w, θ₀, φ₀, lam, rfl⟩ := mem_tunableFamily_iff.mp ht_mem
  obtain ⟨K, θ', φ', θ₀', φ₀', lam', happrox⟩ :=
    approx_tunable_by_multiFixed_halfPi L θ φ w θ₀ φ₀ lam (half_pos hε)
  let M : ℕ := max L K
  obtain ⟨θp, φp, hp⟩ :=
    multiFixedCircuit_pad (Real.pi / 2) (le_max_left L K) (le_max_right L K) θ' φ' θ₀' φ₀' lam'
  refine ⟨M, fun x : Cube m ↦
      circuitOutput (multiFixedCircuit (Real.pi / 2) M (2 * M) θp φp θ₀' φ₀' lam' x.1),
    ⟨θp, φp, θ₀', φ₀', lam', rfl⟩, fun x ↦ ?_⟩
  dsimp only
  rw [hp x.1]
  have h1 := hft x
  have h2 := (happrox x).2
  calc ‖f x - circuitOutput (multiFixedCircuit (Real.pi / 2) L (2 * K) θ' φ' θ₀' φ₀' lam' x.1)‖
      = ‖(f x - circuitOutput (tunableCircuit L θ φ w θ₀ φ₀ lam x.1)) +
          (circuitOutput (tunableCircuit L θ φ w θ₀ φ₀ lam x.1) -
            circuitOutput (multiFixedCircuit (Real.pi / 2) L (2 * K) θ' φ' θ₀' φ₀' lam' x.1))‖ := by
        ring_nf
    _ ≤ ‖f x - circuitOutput (tunableCircuit L θ φ w θ₀ φ₀ lam x.1)‖ +
          ‖circuitOutput (tunableCircuit L θ φ w θ₀ φ₀ lam x.1) -
            circuitOutput (multiFixedCircuit (Real.pi / 2) L (2 * K) θ' φ' θ₀' φ₀' lam' x.1)‖ :=
        norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- Sharp repair (b) of **Theorem 1** (`th.multivariate_fixed`, `main.tex:315-321` & `833-839`):
keeping the literal encoding frequency `α = π`, the monotone family
`multiFixedFamilyScaled Real.pi m (1 / 2)` is uniformly universal on the half-cube
`ScaledCube m (1 / 2)` for all continuous `f : [0, 1 / 2]^m → ℂ` with `|f(x)|² ≤ 1`. -/
theorem universal_multiFixed_literal_halfCube (m : ℕ) :
    IsUniversalUniform (multiFixedFamilyScaled Real.pi m (1 / 2))
      {f : ScaledCube m (1 / 2) → ℂ |
        Continuous f ∧ ∀ x : ScaledCube m (1 / 2), ‖f x‖ ^ 2 ≤ 1} := by
  rw [isUniversalUniform_iff]
  refine ⟨multiFixedFamilyScaled_mono Real.pi m (1 / 2), fun f ⟨hf_cont, hf_bd⟩ ε hε ↦ ?_⟩
  let toHalf : Cube m → ScaledCube m (1 / 2) := fun y ↦
    ⟨fun k ↦ y.1 k / 2, fun k ↦ ⟨by linarith [(y.2 k).1], by linarith [(y.2 k).2]⟩⟩
  have htoHalf_cont : Continuous toHalf :=
    Continuous.subtype_mk (continuous_pi fun k ↦
      ((continuous_apply k).comp continuous_subtype_val).div_const 2) _
  let f2 : Cube m → ℂ := fun y ↦ f (toHalf y)
  have hf2 : f2 ∈ {g : Cube m → ℂ | Continuous g ∧ ∀ y : Cube m, ‖g y‖ ^ 2 ≤ 1} :=
    ⟨hf_cont.comp htoHalf_cont, fun y ↦ hf_bd (toHalf y)⟩
  have hu := isUniversalUniform_iff.mp (universal_multiFixed_halfPi m)
  obtain ⟨K, g, ⟨θ, φ, θ₀, φ₀, lam, rfl⟩, hfg⟩ := hu.2 f2 hf2 ε hε
  refine ⟨K, fun x : ScaledCube m (1 / 2) ↦
      circuitOutput (multiFixedCircuit Real.pi K (2 * K) θ φ θ₀ φ₀ lam x.1),
    ⟨θ, φ, θ₀, φ₀, lam, rfl⟩, fun x ↦ ?_⟩
  let y : Cube m := ⟨fun k ↦ 2 * x.1 k, fun k ↦ ⟨by linarith [(x.2 k).1], by linarith [(x.2 k).2]⟩⟩
  have htoHalf_y : toHalf y = x := by
    apply Subtype.ext
    funext k
    dsimp [toHalf, y]
    ring
  have hmf_eq : multiFixedCircuit (Real.pi / 2) K (2 * K) θ φ θ₀ φ₀ lam y.1 =
      multiFixedCircuit Real.pi K (2 * K) θ φ θ₀ φ₀ lam x.1 := by
    simp only [multiFixedCircuit_eq]
    congr 2
    funext j
    congr 1
    funext k
    simp only [oneGateBlock_eq_matProd]
    congr 1
    funext n
    congr 2
    dsimp [y]
    ring
  have h1 := hfg y
  dsimp only [f2] at h1
  rwa [htoHalf_y, hmf_eq] at h1

end Papers.arxiv_2411_19152
