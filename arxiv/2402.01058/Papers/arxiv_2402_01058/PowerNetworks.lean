module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shakil Rafi, Joshua Lee Padgett, Ukash
   Nakarmi, "Towards an Algebraic Framework For Approximating Functions Using Neural Network
   Polynomials", arXiv:2402.01058 (v1), https://arxiv.org/abs/2402.01058. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01058.SquaringProduct
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Power Neural Networks

Formalizes Section 2.6 and Appendix A.2 (lines 562–575 and 1413–1654) of Rafi, Padgett, and
Nakarmi (`arXiv:2402.01058v1`, `main.tex`) under standard Lean
axioms: `pwrBoundSeq` (`\mathfrak{p}_n`), `pwrNet` (`\pwr_n^{q,ε}`),
`paramCount_tunNet_length_pwrNet_le`,
all six items of `\label{power_prop}`, the `O(ε)` error rate and counterexample refuting
`O(ε^(2q(n-1)))`, and `paramCount_le_sum_pwr_bound`.

## Formalization Notes
- Items (2), (4) of `\label{power_prop}` omit `max 0` on `log_2(ε⁻¹)` when `ε > 1`
  (`length_pwrNet_le_max`, `paramCount_pwrNet_le_max`); `length_pwrNet_le`,
  `paramCount_pwrNet_le` recover the source bounds for `0 < ε ≤ 1`.
- Item (5) omits `ε` on `|x|^q + \mathfrak{p}_{n-1}^q` (present in lines 1609–1618) and
  `\mathfrak{p}_0`; setting `pwrBoundSeq ε x 0 = 1` gives `abs_pow_sub_evalScalar_pwrNet_le`
  and `abs_pow_sub_evalScalar_pwrNet_le_of_le_one`.
- Lines 1444, 1479, 1619 claim `O(ε^(2q(n-1)))` for `n ≥ 2`. The true rate is `O(ε)`
  (`isBigO_pwrNet_sub_pow`), refuted at `q = 3, n = 2, x = 1/3` (`not_isBigO_pwrNet_two_sub_sq`).
-/

public section

namespace Papers.arxiv_2402_01058

open NeuralNetwork NeuralNetwork.ANN Set

/-! ### Growth-Bound Sequence `\mathfrak{p}_n` -/

/-- Recursive magnitude upper-bound sequence `\mathfrak{p}_n(ε, x)` for `pwrNet q ε n`. -/
def pwrBoundSeq (ε x : ℝ) : ℕ → ℝ
  | 0 => 1 | 1 => ε + 2 + 2 * |x| ^ 2
  | k + 2 => ε + 2 * (pwrBoundSeq ε x (k + 1)) ^ 2 + 2 * |x| ^ 2

lemma pwrBoundSeq_def (ε x : ℝ) (n : ℕ) :
    pwrBoundSeq ε x n = match n with
      | 0 => 1 | 1 => ε + 2 + 2 * |x| ^ 2
      | k + 2 => ε + 2 * (pwrBoundSeq ε x (k + 1)) ^ 2 + 2 * |x| ^ 2 := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =] lemma pwrBoundSeq_zero (ε x : ℝ) : pwrBoundSeq ε x 0 = 1 := by rfl
@[simp, grind =] lemma pwrBoundSeq_one (ε x : ℝ) :
    pwrBoundSeq ε x 1 = ε + 2 + 2 * |x| ^ 2 := by rfl
@[simp, grind =] lemma pwrBoundSeq_succ_succ (ε x : ℝ) (k : ℕ) :
    pwrBoundSeq ε x (k + 2) = ε + 2 * (pwrBoundSeq ε x (k + 1)) ^ 2 + 2 * |x| ^ 2 := by rfl
lemma pwrBoundSeq_succ (ε x : ℝ) (n : ℕ) :
    pwrBoundSeq ε x (n + 1) = ε + 2 * (pwrBoundSeq ε x n) ^ 2 + 2 * |x| ^ 2 := by
  rcases n with _ | k <;> [simp; exact pwrBoundSeq_succ_succ ε x k]

/-- For `0 ≤ ε`, every term of `pwrBoundSeq ε x` is at least `1`. -/
theorem one_le_pwrBoundSeq {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : ∀ n : ℕ, 1 ≤ pwrBoundSeq ε x n
  | 0 => by simp
  | n + 1 => by
    have := one_le_pwrBoundSeq hε x n; rw [pwrBoundSeq_succ]
    nlinarith [sq_nonneg |x|, sq_nonneg (pwrBoundSeq ε x n - 1)]

/-- Lower bound `1 ≤ pwrBoundSeq ε x n` whenever `0 < ε`. -/
theorem pwrBoundSeq_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) (n : ℕ) : 1 ≤ pwrBoundSeq ε x n :=
  one_le_pwrBoundSeq hε.le x n
lemma pwrBoundSeq_nonneg {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) (n : ℕ) : 0 ≤ pwrBoundSeq ε x n :=
  zero_le_one.trans (one_le_pwrBoundSeq hε x n)

/-- Monotonicity of `pwrBoundSeq ε x n` in the accuracy parameter `ε ≥ 0`. -/
theorem pwrBoundSeq_mono_eps {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (hε₁ : 0 ≤ ε₁) (x : ℝ) :
    ∀ n : ℕ, pwrBoundSeq ε₁ x n ≤ pwrBoundSeq ε₂ x n
  | 0 => by simp
  | n + 1 => by
    have ih := pwrBoundSeq_mono_eps hε hε₁ x n; rw [pwrBoundSeq_succ, pwrBoundSeq_succ]
    nlinarith [mul_self_le_mul_self (pwrBoundSeq_nonneg hε₁ x n) ih]

/-! ### Recursive Power Neural Network `pwrNet` -/

private noncomputable def pwrNetAux (q ε : ℝ) :
    ℕ → { Φ : ANN // Φ.inDim = 1 ∧ Φ.outDim = 1 }
  | 0 => ⟨affNet (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1), rfl, rfl⟩
  | n + 1 =>
    let P := (pwrNetAux q ε n).1; let L := P.length; let S := sameDepthStack L ![tunNet L, P]
    have hL : ∀ k : Fin 2, (![tunNet L, P] k).length = L := fun k ↦ by
      fin_cases k; exacts [length_tunNet P.one_le_length, rfl]
    have hSin : S.inDim = (cpyNet 2 1).outDim := by
      rw [inDim_sameDepthStack, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, inDim_tunNet, (pwrNetAux q ε n).2.1, outDim_cpyNet]
    have hSout : (prdNet q ε).inDim = (S.comp (cpyNet 2 1) hSin).outDim := by
      rw [outDim_comp, outDim_sameDepthStack hL, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, outDim_tunNet, (pwrNetAux q ε n).2.2,
        inDim_prdNet]
    ⟨(prdNet q ε).comp (S.comp (cpyNet 2 1) hSin) hSout,
      by rw [inDim_comp, inDim_comp, inDim_cpyNet], by rw [outDim_comp, outDim_prdNet]⟩

/-- Recursive power neural network `\pwr_n^{q,ε}` approximating `x ↦ x ^ n` on `ℝ`. -/
noncomputable def pwrNet (q ε : ℝ) (n : ℕ) : ANN := (pwrNetAux q ε n).1

@[simp, grind =] lemma inDim_pwrNet (q ε : ℝ) (n : ℕ) : (pwrNet q ε n).inDim = 1 :=
  (pwrNetAux q ε n).2.1
@[simp, grind =] lemma outDim_pwrNet (q ε : ℝ) (n : ℕ) : (pwrNet q ε n).outDim = 1 :=
  (pwrNetAux q ε n).2.2
lemma pwrNet_zero (q ε : ℝ) :
    pwrNet q ε 0 = affNet (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) := by rfl
lemma pwrNet_succ (q ε : ℝ) (n : ℕ)
    (hSin : (sameDepthStack (pwrNet q ε n).length
      ![tunNet (pwrNet q ε n).length, pwrNet q ε n]).inDim = (cpyNet 2 1).outDim)
    (hSout : (prdNet q ε).inDim = ((sameDepthStack (pwrNet q ε n).length
      ![tunNet (pwrNet q ε n).length, pwrNet q ε n]).comp (cpyNet 2 1) hSin).outDim) :
    pwrNet q ε (n + 1) =
      (prdNet q ε).comp ((sameDepthStack (pwrNet q ε n).length
        ![tunNet (pwrNet q ε n).length, pwrNet q ε n]).comp (cpyNet 2 1) hSin) hSout := by rfl

/-- Left-associated recursive decomposition of `pwrNet q ε (n + 1)` via `comp₃`. -/
theorem pwrNet_succ_left_assoc (q ε : ℝ) (n : ℕ)
    (h₁₂ : (prdNet q ε).inDim = (sameDepthStack (pwrNet q ε n).length
      ![tunNet (pwrNet q ε n).length, pwrNet q ε n]).outDim)
    (h₂₃ : (sameDepthStack (pwrNet q ε n).length
      ![tunNet (pwrNet q ε n).length, pwrNet q ε n]).inDim = (cpyNet 2 1).outDim) :
    pwrNet q ε (n + 1) =
      ((prdNet q ε).comp (sameDepthStack (pwrNet q ε n).length
        ![tunNet (pwrNet q ε n).length, pwrNet q ε n]) h₁₂).comp (cpyNet 2 1) h₂₃ := by
  rw [pwrNet_succ q ε n h₂₃ h₁₂]
  exact (comp₃_eq_comp_comp (prdNet q ε) _ (cpyNet 2 1) h₁₂ h₂₃).symm

private lemma pwrStack_lengths (q ε : ℝ) (n : ℕ) : ∀ k : Fin 2,
    (![tunNet (pwrNet q ε n).length, pwrNet q ε n] k).length = (pwrNet q ε n).length :=
  fun k ↦ by fin_cases k; exacts [length_tunNet (pwrNet q ε n).one_le_length, rfl]
private lemma pwrStack_inDim (q ε : ℝ) (n : ℕ) :
    (sameDepthStack (pwrNet q ε n).length
      ![tunNet (pwrNet q ε n).length, pwrNet q ε n]).inDim = (cpyNet 2 1).outDim := by
  simp [inDim_sameDepthStack, Fin.sum_univ_two, outDim_cpyNet]
private lemma pwrStack_outDim (q ε : ℝ) (n : ℕ) :
    (sameDepthStack (pwrNet q ε n).length
      ![tunNet (pwrNet q ε n).length, pwrNet q ε n]).outDim = 2 := by
  simp [outDim_sameDepthStack (pwrStack_lengths q ε n), Fin.sum_univ_two]
private noncomputable def pwrPreNet (q ε : ℝ) (n : ℕ) : ANN :=
  (sameDepthStack (pwrNet q ε n).length ![tunNet (pwrNet q ε n).length, pwrNet q ε n]).comp
    (cpyNet 2 1) (pwrStack_inDim q ε n)
private lemma length_pwrPreNet (q ε : ℝ) (n : ℕ) :
    (pwrPreNet q ε n).length = (pwrNet q ε n).length := by
  have := (pwrNet q ε n).one_le_length
  rw [pwrPreNet, length_comp, length_sameDepthStack this, length_cpyNet]; omega
private lemma dimAt_pwrPreNet_of_pos (q ε : ℝ) (n : ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjL : j ≤ (pwrNet q ε n).length) :
    (pwrPreNet q ε n).dimAt j =
      (tunNet (pwrNet q ε n).length).dimAt j + (pwrNet q ε n).dimAt j := by
  rw [pwrPreNet, dimAt_comp_of_le _ _ _ (by rw [length_cpyNet]; exact hj1), length_cpyNet,
    Nat.add_sub_cancel, dimAt_sameDepthStack (pwrNet q ε n).one_le_length _ hjL,
    Fin.sum_univ_two]; rfl
private lemma pwrNet_succ_eq_pwrPreNet (q ε : ℝ) (n : ℕ) :
    pwrNet q ε (n + 1) = (prdNet q ε).comp (pwrPreNet q ε n)
      ((inDim_prdNet q ε).trans (pwrStack_outDim q ε n).symm) := by rfl

@[simp, grind =] lemma length_pwrNet_zero (q ε : ℝ) : (pwrNet q ε 0).length = 1 := by
  rw [pwrNet_zero, length_affNet]

/-- Exact depth formula `(pwrNet q ε n).length = n * ((prdNet q ε).length - 1) + 1`. -/
theorem length_pwrNet (q ε : ℝ) :
    ∀ n : ℕ, (pwrNet q ε n).length = n * ((prdNet q ε).length - 1) + 1
  | 0 => by simp
  | n + 1 => by
    have := two_le_length_prdNet q ε; have ih := length_pwrNet q ε n
    rw [pwrNet_succ_eq_pwrPreNet, length_comp, length_pwrPreNet, ih, Nat.add_mul, one_mul]; omega

/-- For `n ≥ 1`, `pwrNet q ε n` has depth at least `2`. -/
theorem two_le_length_pwrNet {q ε : ℝ} {n : ℕ} (hn : 1 ≤ n) : 2 ≤ (pwrNet q ε n).length := by
  have := two_le_length_prdNet q ε
  have := Nat.mul_pos hn (by omega : 0 < (prdNet q ε).length - 1); rw [length_pwrNet]; omega

/-- Strict monotonicity of `(pwrNet q ε n).length` with respect to `n`. -/
theorem length_pwrNet_strictMono {q ε : ℝ} {m n : ℕ} (h : m < n) :
    (pwrNet q ε m).length < (pwrNet q ε n).length := by
  have := two_le_length_prdNet q ε
  have := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < (prdNet q ε).length - 1)
  rw [length_pwrNet, length_pwrNet]; omega
lemma length_pwrNet_mono {q ε : ℝ} {m n : ℕ} (h : m ≤ n) :
    (pwrNet q ε m).length ≤ (pwrNet q ε n).length :=
  (eq_or_lt_of_le h).elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ (length_pwrNet_strictMono hlt).le

/-- Symmetry of the binary product network `prdNet q ε` in its two scalar arguments. -/
theorem evalBin_prdNet_comm (q ε x y : ℝ) :
    evalBin (prdNet q ε) relu (inDim_prdNet q ε) (outDim_prdNet q ε) x y =
      evalBin (prdNet q ε) relu (inDim_prdNet q ε) (outDim_prdNet q ε) y x := by
  rw [evalBin_prdNet, evalBin_prdNet, add_comm x y]; ring

private lemma evalScalar_congr {Φ₁ Φ₂ : ANN} (h : Φ₁ = Φ₂) (a : ℝ → ℝ)
    (hin₁ : Φ₁.inDim = 1) (hout₁ : Φ₁.outDim = 1)
    (hin₂ : Φ₂.inDim = 1) (hout₂ : Φ₂.outDim = 1) (x : ℝ) :
    evalScalar Φ₁ a hin₁ hout₁ x = evalScalar Φ₂ a hin₂ hout₂ x := by subst h; rfl

@[simp, grind =] theorem evalScalar_pwrNet_zero (q ε x : ℝ) :
    evalScalar (pwrNet q ε 0) relu (inDim_pwrNet q ε 0) (outDim_pwrNet q ε 0) x = 1 := by
  rw [evalScalar_congr (pwrNet_zero q ε) relu _ _ (inDim_affNet _ _) (outDim_affNet _ _) x,
    evalScalar_apply, realizeAt_apply]
  change (affNet (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1)).realize relu _ _ = 1; simp

private lemma realizeAt_pwrPreNet (q ε : ℝ) (n : ℕ) (x : ℝ) :
    (pwrPreNet q ε n).realizeAt relu (by rw [pwrPreNet, inDim_comp, inDim_cpyNet])
      (pwrStack_outDim q ε n) (fun _ ↦ x) =
      ![x, evalScalar (pwrNet q ε n) relu (inDim_pwrNet q ε n) (outDim_pwrNet q ε n) x] := by
  let P := pwrNet q ε n; let S := sameDepthStack P.length ![tunNet P.length, P]
  have hL := pwrStack_lengths q ε n; have hSin := pwrStack_inDim q ε n
  have hOutS := pwrStack_outDim q ε n
  have hSin1 : S.inDim = 2 * 1 := hSin.trans (outDim_cpyNet 2 1)
  change (S.comp (cpyNet 2 1) hSin).realizeAt relu _ _ (fun _ ↦ x) = _
  rw [realizeAt_comp S (cpyNet 2 1) hSin relu (inDim_cpyNet 2 1) (outDim_cpyNet 2 1)
      hSin1 hOutS (fun _ ↦ x),
    show (cpyNet 2 1).realizeAt relu (inDim_cpyNet 2 1) (outDim_cpyNet 2 1) (fun _ ↦ x) =
      concatVec (fun _ : Fin 2 ↦ fun _ : Fin 1 ↦ x) from by
        ext i; rw [realizeAt_apply]
        change (cpyNet 2 1).realize relu (fun _ : Fin 1 ↦ x)
          (Fin.cast (outDim_cpyNet 2 1).symm i) = _
        rw [realize_cpyNet]; simp [concatVec_def],
    realizeAt_def, show castVec hSin1 (concatVec (fun _ : Fin 2 ↦ fun _ : Fin 1 ↦ x)) =
      sigmaConcatVec (fun k : Fin 2 ↦ fun _ : Fin (![tunNet P.length, P] k).inDim ↦ x) from by
      ext idx; rw [castVec_apply, concatVec_def, sigmaConcatVec_def],
    realize_sameDepthStack hL relu]
  ext j; rw [castVec_apply, castVec_apply]; fin_cases j
  · have hidx : Fin.cast (outDim_sameDepthStack hL) (Fin.cast hOutS.symm ⟨0, by decide⟩) =
        finSigmaFinEquiv (⟨(0 : Fin 2), ⟨0, by rw [Matrix.cons_val_zero, outDim_tunNet]; decide⟩⟩ :
          (k : Fin 2) × Fin (![tunNet P.length, P] k).outDim) := by
      ext; simp [finSigmaFinEquiv_apply]
    change sigmaConcatVec (fun k ↦ (![tunNet P.length, P] k).realize relu (fun _ ↦ x)) _ = x
    rw [hidx, sigmaConcatVec_apply]
    have h0 := congrFun (realizeAt_tunNet P.length (fun _ ↦ x)) 0; rw [realizeAt_apply] at h0
    rwa [show (⟨0, by rw [Matrix.cons_val_zero, outDim_tunNet]; decide⟩ :
      Fin (![tunNet P.length, P] 0).outDim) = Fin.cast (outDim_tunNet P.length).symm 0 from by
        ext; simp [Fin.cast]]
  · have hidx : Fin.cast (outDim_sameDepthStack hL) (Fin.cast hOutS.symm ⟨1, by decide⟩) =
        finSigmaFinEquiv (⟨(1 : Fin 2), ⟨0, by
          rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, outDim_pwrNet]; decide⟩⟩ :
          (k : Fin 2) × Fin (![tunNet P.length, P] k).outDim) := by
      ext; simp [finSigmaFinEquiv_apply, outDim_tunNet]
    change sigmaConcatVec (fun k ↦ (![tunNet P.length, P] k).realize relu (fun _ ↦ x)) _ =
      evalScalar (pwrNet q ε n) relu (inDim_pwrNet q ε n) (outDim_pwrNet q ε n) x
    rw [hidx, sigmaConcatVec_apply, evalScalar_apply, realizeAt_apply]
    change P.realize relu _ _ = _; congr 1

/-- Recursive scalar evaluation of `pwrNet q ε (n + 1)` via `prdNet q ε`. -/
@[simp, grind =] theorem evalScalar_pwrNet_succ (q ε : ℝ) (n : ℕ) (x : ℝ) :
    evalScalar (pwrNet q ε (n + 1)) relu
        (inDim_pwrNet q ε (n + 1)) (outDim_pwrNet q ε (n + 1)) x =
      evalBin (prdNet q ε) relu (inDim_prdNet q ε) (outDim_prdNet q ε) x
        (evalScalar (pwrNet q ε n) relu (inDim_pwrNet q ε n) (outDim_pwrNet q ε n) x) := by
  have hSout := (inDim_prdNet q ε).trans (pwrStack_outDim q ε n).symm
  rw [evalScalar_congr (pwrNet_succ_eq_pwrPreNet q ε n) relu _ _
      (by rw [inDim_comp, pwrPreNet, inDim_comp, inDim_cpyNet])
      (by rw [outDim_comp, outDim_prdNet]) x,
    evalScalar_apply, realizeAt_comp (prdNet q ε) (pwrPreNet q ε n) hSout relu
      (by rw [pwrPreNet, inDim_comp, inDim_cpyNet]) (pwrStack_outDim q ε n) (inDim_prdNet q ε)
      (outDim_prdNet q ε), realizeAt_pwrPreNet, evalBin_apply]

theorem evalScalar_pwrNet_succ_comm (q ε : ℝ) (n : ℕ) (x : ℝ) :
    evalScalar (pwrNet q ε (n + 1)) relu
        (inDim_pwrNet q ε (n + 1)) (outDim_pwrNet q ε (n + 1)) x =
      evalBin (prdNet q ε) relu (inDim_prdNet q ε) (outDim_prdNet q ε)
        (evalScalar (pwrNet q ε n) relu (inDim_pwrNet q ε n) (outDim_pwrNet q ε n) x) x := by
  rw [evalScalar_pwrNet_succ, evalBin_prdNet_comm]

/-! ### Hidden-Layer Width Bounds and Tunneling Parameter Domination -/

private lemma dimAt_pwrNet_succ_hidden (q ε : ℝ) (m : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkL : k < (pwrNet q ε (m + 1)).length) :
    (pwrNet q ε (m + 1)).dimAt k =
      if k < (pwrNet q ε m).length then 2 + (pwrNet q ε m).dimAt k else 24 := by
  rw [pwrNet_succ_eq_pwrPreNet, dimAt_comp, length_pwrPreNet]
  split_ifs with hlt
  · rw [dimAt_pwrPreNet_of_pos q ε m hk1 hlt.le,
      dimAt_tunNet_of_two_le (by omega) hlt.le, ite_eq_right_iff.mpr (by omega)]
  · have : (pwrNet q ε (m + 1)).length = (prdNet q ε).length + (pwrNet q ε m).length - 1 := by
      rw [pwrNet_succ_eq_pwrPreNet, length_comp, length_pwrPreNet]
    exact dimAt_prdNet_of_lt q ε (by omega) (by omega)

private lemma dimAt_pwrNet_bounds {q ε : ℝ} :
    ∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k → k < (pwrNet q ε n).length →
      24 ≤ (pwrNet q ε n).dimAt k ∧ (pwrNet q ε n).dimAt k ≤ 24 + 2 * (n - 1)
  | 0, _, hn, _, _ => by omega
  | 1, k, _, hk1, hkL => by
    rw [dimAt_pwrNet_succ_hidden q ε 0 hk1 hkL, length_pwrNet_zero,
      ite_eq_right_iff.mpr (by omega)]; omega
  | m + 2, k, _, hk1, hkL => by
    rw [dimAt_pwrNet_succ_hidden q ε (m + 1) hk1 hkL]
    split_ifs with hlt
    · obtain ⟨hlo, hhi⟩ := dimAt_pwrNet_bounds (by omega : 1 ≤ m + 1) hk1 hlt; omega
    · omega

/-- Every hidden layer of `pwrNet q ε n` (`n ≥ 1`) has width at least `24`. -/
theorem twenty_four_le_dimAt_pwrNet {q ε : ℝ} {n k : ℕ} (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkL : k < (pwrNet q ε n).length) : 24 ≤ (pwrNet q ε n).dimAt k :=
  (dimAt_pwrNet_bounds hn hk1 hkL).1
/-- Every hidden layer of `pwrNet q ε n` (`n ≥ 1`) has width at most `24 + 2 * (n - 1)`. -/
theorem dimAt_pwrNet_le_of_lt {q ε : ℝ} {n k : ℕ} (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkL : k < (pwrNet q ε n).length) :
    (pwrNet q ε n).dimAt k ≤ 24 + 2 * (n - 1) := (dimAt_pwrNet_bounds hn hk1 hkL).2
/-- Upper bound on the maximum hidden width of `pwrNet q ε n` for `n ≥ 1`. -/
theorem maxHiddenWidth_pwrNet_le {q ε : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (pwrNet q ε n).maxHiddenWidth ≤ 24 + 2 * (n - 1) :=
  (maxHiddenWidth_le_iff _).mpr fun _ hk1 hkL ↦ dimAt_pwrNet_le_of_lt hn hk1 hkL

/-- Tunneling parameter count domination: `(tunNet (pwrNet q ε n).length).paramCount ≤
(pwrNet q ε n).paramCount` for every `n : ℕ`. -/
theorem paramCount_tunNet_length_pwrNet_le (q ε : ℝ) (n : ℕ) :
    (tunNet (pwrNet q ε n).length).paramCount ≤ (pwrNet q ε n).paramCount := by
  refine paramCount_tunNet_le_of_widths (pwrNet q ε n).one_le_length rfl
    (by simp) (by simp) fun k hk1 hkL ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [length_pwrNet_zero] at hkL; omega
  · exact le_trans (by decide : 2 ≤ 24) (twenty_four_le_dimAt_pwrNet hn hk1 hkL)

/-! ### Magnitude Bound `abs_evalScalar_pwrNet_le` -/

/-- Pointwise magnitude bound `|evalScalar (pwrNet q ε n) relu _ _ x| ≤ pwrBoundSeq ε x n`. -/
theorem abs_evalScalar_pwrNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) :
    ∀ (n : ℕ) (x : ℝ),
      |evalScalar (pwrNet q ε n) relu (inDim_pwrNet q ε n) (outDim_pwrNet q ε n) x| ≤
        pwrBoundSeq ε x n
  | 0, x => by simp
  | n + 1, x => by
    have ih := abs_evalScalar_pwrNet_le hε hq n x
    set y := evalScalar (pwrNet q ε n) relu (inDim_pwrNet q ε n) (outDim_pwrNet q ε n) x
    rw [evalScalar_pwrNet_succ, pwrBoundSeq_succ]; have := abs_evalBin_prdNet_le hε hq x y
    have : y ^ 2 ≤ (pwrBoundSeq ε x n) ^ 2 :=
      (sq_abs y).symm ▸ pow_le_pow_left₀ (abs_nonneg y) ih 2
    linarith [sq_abs x]

/-! ### Structural and Approximation Properties of `pwrNet` -/

/-- Continuity of the scalar ReLU realization of `pwrNet q ε n` on `ℝ`. -/
theorem continuous_evalScalar_pwrNet (q ε : ℝ) (n : ℕ) :
    Continuous (evalScalar (pwrNet q ε n) relu (inDim_pwrNet q ε n) (outDim_pwrNet q ε n)) :=
  continuous_evalScalar (pwrNet q ε n) continuous_relu (inDim_pwrNet q ε n) (outDim_pwrNet q ε n)

/-- Depth upper bound for `pwrNet q ε n` valid for all `0 < ε`, `2 < q`, and `n : ℕ`. -/
theorem length_pwrNet_le_max {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (n : ℕ) :
    ((pwrNet q ε n).length : ℝ) ≤
      (n : ℝ) * ((q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q) - 1) + 1 := by
  have := length_prdNet_le_max hε hq
  rw [length_pwrNet, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (prdNet q ε).one_le_length,
    Nat.cast_one]; nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Depth upper bound for `pwrNet q ε n` when `0 < ε ≤ 1` and `2 < q`. -/
theorem length_pwrNet_le {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 < q) (n : ℕ) :
    ((pwrNet q ε n).length : ℝ) ≤
      (n : ℝ) * ((q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q) - 1) + 1 := by
  have h := length_pwrNet_le_max hε hq n
  rwa [max_eq_right (Real.logb_nonneg (by norm_num) ((one_le_inv₀ hε).mpr hε1))] at h

@[simp, grind =] lemma dimAt_pwrNet_zero_one (q ε : ℝ) : (pwrNet q ε 0).dimAt 1 = 1 := by
  rw [pwrNet_zero, dimAt_def, dims_affNet]; rfl

/-- Exact first-layer width of `pwrNet q ε n`: `1` at `n = 0`, `24 + 2 * (n - 1)` for `n ≥ 1`. -/
theorem dimAt_pwrNet_one (q ε : ℝ) :
    ∀ n : ℕ, (pwrNet q ε n).dimAt 1 = if n = 0 then 1 else 24 + 2 * (n - 1)
  | 0 => by simp
  | 1 => by
    rw [dimAt_pwrNet_succ_hidden q ε 0 le_rfl (two_le_length_pwrNet le_rfl), length_pwrNet_zero]
    simp
  | m + 2 => by
    have := two_le_length_pwrNet (q := q) (ε := ε) (by omega : 1 ≤ m + 1)
    have ih := dimAt_pwrNet_one q ε (m + 1)
    rw [dimAt_pwrNet_succ_hidden q ε (m + 1) le_rfl (two_le_length_pwrNet (by omega)),
      ite_eq_left_iff.mpr (by omega), ih]; simp; omega
lemma dimAt_pwrNet_one_of_pos (q ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (pwrNet q ε n).dimAt 1 = 24 + 2 * (n - 1) := by
  rw [dimAt_pwrNet_one, ite_eq_right_iff.mpr (by omega)]

/-- Exact penultimate layer width of `pwrNet q ε n`: `1` at `n = 0`, `24` for `n ≥ 1`. -/
theorem dimAt_pwrNet_hiddenLength (q ε : ℝ) (n : ℕ) :
    (pwrNet q ε n).dimAt (pwrNet q ε n).hiddenLength = if n = 0 then 1 else 24 := by
  rcases n with _ | m; · simp [hiddenLength_def]
  · have := two_le_length_pwrNet (q := q) (ε := ε) (by omega : 1 ≤ m + 1)
    have := two_le_length_prdNet q ε
    have : (pwrNet q ε (m + 1)).length = (prdNet q ε).length + (pwrNet q ε m).length - 1 := by
      rw [length_pwrNet, length_pwrNet, Nat.add_mul, one_mul]; omega
    rw [hiddenLength_def, dimAt_pwrNet_succ_hidden q ε m (by omega) (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Exact parameter count of `pwrNet q ε 0`: `2`. -/
@[simp, grind =] theorem paramCount_pwrNet_zero (q ε : ℝ) : (pwrNet q ε 0).paramCount = 2 := by
  rw [pwrNet_zero, paramCount_affNet]

private lemma paramCount_pwrNet_succ_le (q ε : ℝ) (m : ℕ) :
    (pwrNet q ε (m + 1)).paramCount ≤
      4 * (pwrNet q ε m).paramCount + ((prdNet q ε).paramCount + 624) := by
  have htun : ∀ j, (tunNet (pwrNet q ε m).length).dimAt j ≤ (pwrNet q ε m).dimAt j := by
    refine dimAt_tunNet_le_of_widths (pwrNet q ε m).one_le_length rfl (by simp) (by simp)
      fun i hi1 hiL ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [length_pwrNet_zero] at hiL; omega
    · exact le_trans (by decide : 2 ≤ 24) (twenty_four_le_dimAt_pwrNet hm hi1 hiL)
  have hSCdim : ∀ j ≤ (pwrNet q ε m).length,
      (pwrPreNet q ε m).dimAt j ≤ 2 * (pwrNet q ε m).dimAt j := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [dimAt_zero, pwrPreNet, inDim_comp, inDim_cpyNet, dimAt_zero, inDim_pwrNet]; omega
    · rw [dimAt_pwrPreNet_of_pos q ε m hjpos hj]; have := htun j; omega
  have hSCparam : (pwrPreNet q ε m).paramCount ≤ 4 * (pwrNet q ε m).paramCount := by
    rw [paramCount_eq_sum_dimAt, paramCount_eq_sum_dimAt, length_pwrPreNet, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ by
      rw [Finset.mem_range] at hk; nlinarith [hSCdim (k + 1) hk, hSCdim k hk.le]
  have hSCpen : (pwrPreNet q ε m).dimAt (pwrPreNet q ε m).hiddenLength ≤ 26 := by
    rw [hiddenLength_def, length_pwrPreNet]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [length_pwrNet_zero, Nat.sub_self, dimAt_zero, pwrPreNet, inDim_comp, inDim_cpyNet]
      omega
    · have h2L := two_le_length_pwrNet (q := q) (ε := ε) hm
      rw [dimAt_pwrPreNet_of_pos q ε m (by omega) (by omega),
        dimAt_tunNet_of_two_le h2L (by omega), ite_eq_right_iff.mpr (by omega)]
      have : (pwrNet q ε m).dimAt ((pwrNet q ε m).length - 1) = 24 := by
        simpa [hiddenLength_def, hm.ne'] using dimAt_pwrNet_hiddenLength q ε m
      omega
  have hcomp := paramCount_comp_le (prdNet q ε) (pwrPreNet q ε m)
    ((inDim_prdNet q ε).trans (pwrStack_outDim q ε m).symm)
  change (pwrNet q ε (m + 1)).paramCount ≤ _ at hcomp; rw [dimAt_prdNet_one] at hcomp; omega

private lemma paramCount_pwrNet_unroll (q ε : ℝ) :
    ∀ n : ℕ, ((pwrNet q ε n).paramCount : ℝ) ≤
      (4 : ℝ) ^ n * 2 + (((4 : ℝ) ^ n - 1) / 3) * (((prdNet q ε).paramCount : ℝ) + 624)
  | 0 => by simp
  | m + 1 => by
    have : ((pwrNet q ε (m + 1)).paramCount : ℝ) ≤
        4 * ((pwrNet q ε m).paramCount : ℝ) + (((prdNet q ε).paramCount : ℝ) + 624) := by
      exact_mod_cast paramCount_pwrNet_succ_le q ε m
    have ih := paramCount_pwrNet_unroll q ε m; rw [pow_succ']; linarith

/-- Parameter count upper bound for `pwrNet q ε n` valid for all `0 < ε`, `2 < q`, `1 ≤ n`. -/
theorem paramCount_pwrNet_le_max {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) {n : ℕ} (hn : 1 ≤ n) :
    ((pwrNet q ε n).paramCount : ℝ) ≤
      (4 : ℝ) ^ ((n : ℝ) + 3 / 2) +
        (((4 : ℝ) ^ (n + 1) - 1) / 3) *
          ((360 * q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q + 1) + 372) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine (paramCount_pwrNet_unroll q ε (m + 1)).trans ?_
  have := paramCount_prdNet_le_max hε hq
  have : (1 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
  have h4le : ((4 : ℝ) ^ (m + 1) - 1) / 3 ≤ ((4 : ℝ) ^ (m + 1 + 1) - 1) / 3 :=
    div_le_div_of_nonneg_right (sub_le_sub_right (pow_le_pow_right₀ (by norm_num) (by omega)) 1)
      (by norm_num)
  have hrhs : 0 ≤ (360 * q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q + 1) + 372 := by
    have : 0 < q - 2 := by linarith
    have : 0 ≤ max 0 (Real.logb 2 (ε⁻¹)) := le_max_left 0 _; positivity
  have h43 : (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 3 / 2) = (4 : ℝ) ^ (m + 1) * 8 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h43]
  linarith [(mul_le_mul_of_nonneg_left (by linarith : ((prdNet q ε).paramCount : ℝ) + 624 ≤
    (360 * q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q + 1) + 372)
    (by linarith : 0 ≤ ((4 : ℝ) ^ (m + 1) - 1) / 3)).trans (mul_le_mul_of_nonneg_right h4le hrhs)]

/-- Parameter count upper bound for `pwrNet q ε n` when `0 < ε ≤ 1`, `2 < q`, and `1 ≤ n`. -/
theorem paramCount_pwrNet_le {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 < q)
    {n : ℕ} (hn : 1 ≤ n) :
    ((pwrNet q ε n).paramCount : ℝ) ≤
      (4 : ℝ) ^ ((n : ℝ) + 3 / 2) +
        (((4 : ℝ) ^ (n + 1) - 1) / 3) *
          ((360 * q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q + 1) + 372) := by
  have h := paramCount_pwrNet_le_max hε hq hn
  rwa [max_eq_right (Real.logb_nonneg (by norm_num) ((one_le_inv₀ hε).mpr hε1))] at h

/-- Exact zero error of `pwrNet q ε 0` approximating `x ^ 0 = 1`. -/
theorem abs_pow_sub_evalScalar_pwrNet_zero (q ε x : ℝ) :
    |x ^ 0 - evalScalar (pwrNet q ε 0) relu (inDim_pwrNet q ε 0) (outDim_pwrNet q ε 0) x| = 0 := by
  simp

/-- Sharp recursive error bound for `pwrNet q ε n` (`1 ≤ n`, `0 < ε`, `2 < q`). -/
theorem abs_pow_sub_evalScalar_pwrNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |x ^ n - evalScalar (pwrNet q ε n) relu (inDim_pwrNet q ε n) (outDim_pwrNet q ε n) x| ≤
      |x * (x ^ (n - 1) -
        evalScalar (pwrNet q ε (n - 1)) relu
          (inDim_pwrNet q ε (n - 1)) (outDim_pwrNet q ε (n - 1)) x)| +
        ε * (1 + |x| ^ q + (pwrBoundSeq ε x (n - 1)) ^ q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp only [Nat.add_sub_cancel]
  set y := evalScalar (pwrNet q ε m) relu (inDim_pwrNet q ε m) (outDim_pwrNet q ε m) x
  rw [evalScalar_pwrNet_succ]
  set z := evalBin (prdNet q ε) relu (inDim_prdNet q ε) (outDim_prdNet q ε) x y
  have : |x ^ (m + 1) - z| ≤ |x * (x ^ m - y)| + |x * y - z| := by
    rw [show x ^ (m + 1) - z = x * (x ^ m - y) + (x * y - z) by rw [pow_succ']; ring]
    exact abs_add_le _ _
  have := abs_mul_sub_evalBin_prdNet_le_add hε hq x y
  have hy_le : |y| ^ q ≤ (pwrBoundSeq ε x m) ^ q :=
    Real.rpow_le_rpow (abs_nonneg y) (abs_evalScalar_pwrNet_le hε hq m x) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hy_le hε.le]

/-- Recursive error bound for `pwrNet q ε n` (`1 ≤ n`, `0 < ε ≤ 1`, `2 < q`). -/
theorem abs_pow_sub_evalScalar_pwrNet_le_of_le_one {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 2 < q) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |x ^ n - evalScalar (pwrNet q ε n) relu (inDim_pwrNet q ε n) (outDim_pwrNet q ε n) x| ≤
      |x * (x ^ (n - 1) -
        evalScalar (pwrNet q ε (n - 1)) relu
          (inDim_pwrNet q ε (n - 1)) (outDim_pwrNet q ε (n - 1)) x)| +
        ε + |x| ^ q + (pwrBoundSeq ε x (n - 1)) ^ q := by
  refine (abs_pow_sub_evalScalar_pwrNet_le hε hq hn x).trans ?_
  have := Real.rpow_nonneg (abs_nonneg x) q
  have := Real.rpow_nonneg (pwrBoundSeq_nonneg hε.le x (n - 1)) q; nlinarith

/-! ### `O(ε)` Asymptotic Error Rate and Counterexample to `O(ε ^ (2 * q * (n - 1)))` -/

/-- Uniform linear error bound on `ε ∈ (0, 1]` for `pwrNet q ε n` at fixed `q > 2`, `n`, `x`. -/
theorem exists_const_abs_pow_sub_evalScalar_pwrNet_le {q : ℝ} (hq : 2 < q) (n : ℕ) (x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      |x ^ n - evalScalar (pwrNet q ε n) relu (inDim_pwrNet q ε n) (outDim_pwrNet q ε n) x| ≤
        C * ε := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun ε _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨C, _, hC⟩ := ih; let B := |x| * C + (1 + |x| ^ q + (pwrBoundSeq 1 x m) ^ q)
    refine ⟨B, by have := Real.rpow_nonneg (abs_nonneg x) q
                  have := Real.rpow_nonneg (pwrBoundSeq_nonneg zero_le_one x m) q; positivity,
      fun ε hε ↦ ?_⟩
    have hstep := abs_pow_sub_evalScalar_pwrNet_le hε.1 hq (Nat.succ_pos m) x
    rw [Nat.succ_sub_one, abs_mul] at hstep
    have hp_le : (pwrBoundSeq ε x m) ^ q ≤ (pwrBoundSeq 1 x m) ^ q :=
      Real.rpow_le_rpow (pwrBoundSeq_nonneg hε.1.le x m)
        (pwrBoundSeq_mono_eps hε.2 hε.1.le x m) (by linarith)
    have := mul_le_mul_of_nonneg_left (hC ε hε) (abs_nonneg x)
    have := mul_le_mul_of_nonneg_left (by linarith :
      1 + |x| ^ q + (pwrBoundSeq ε x m) ^ q ≤ 1 + |x| ^ q + (pwrBoundSeq 1 x m) ^ q) hε.1.le
    change _ ≤ B * ε; dsimp only [B]; linarith

/-- For fixed `q > 2`, `n : ℕ`, and `x : ℝ`, the approximation error of `pwrNet q ε n` at `x`
is `O(ε)` as `ε → 0⁺`. -/
theorem isBigO_pwrNet_sub_pow {q : ℝ} (hq : 2 < q) (n : ℕ) (x : ℝ) :
    (fun ε ↦ |x ^ n -
      evalScalar (pwrNet q ε n) relu (inDim_pwrNet q ε n) (outDim_pwrNet q ε n) x|) =O[
        nhdsWithin 0 (Ioi 0)] id := by
  obtain ⟨C, _, hC⟩ := exists_const_abs_pow_sub_evalScalar_pwrNet_le hq n x
  refine Asymptotics.IsBigO.of_bound C ?_
  have hmem : Ioc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    Metric.mem_nhdsWithin_iff.mpr ⟨1, zero_lt_one, fun ε hε ↦ ⟨hε.2, by
      have hb := hε.1; rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hε.2] at hb
      exact hb.le⟩⟩
  refine Filter.mem_of_superset hmem fun ε hε ↦ ?_
  change ‖|_ - _|‖ ≤ C * ‖id ε‖
  rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, id_eq, abs_of_pos hε.1]; exact hC ε hε

private lemma tentMap_iterate_mul_half_pow :
    ∀ (r : ℕ) {w : ℝ}, w ∈ Icc (0 : ℝ) 1 → tentMap^[r] (w * (2⁻¹ : ℝ) ^ r) = w
  | 0, _, _ => by simp
  | r + 1, w, hw => by
    have : (2⁻¹ : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hz0 : 0 ≤ w * (2⁻¹ : ℝ) ^ (r + 1) := mul_nonneg hw.1 (by positivity)
    have hz1 : w * (2⁻¹ : ℝ) ^ (r + 1) ≤ 1 / 2 := by rw [pow_succ]; nlinarith [hw.1, hw.2]
    have hstep : tentMap (w * (2⁻¹ : ℝ) ^ (r + 1)) = w * (2⁻¹ : ℝ) ^ r := by
      rw [tentMap_def, relu_eq_self_of_nonneg hz0, relu_eq_zero_of_nonpos (by linarith),
        relu_eq_zero_of_nonpos (by linarith), pow_succ]; ring
    rw [Function.iterate_succ_apply, hstep, tentMap_iterate_mul_half_pow r hw]

private lemma evalScalar_sqrNet_three_prdDelta_at {m : ℕ} (hm : 2 ≤ m) {z s : ℝ}
    (hz0 : 0 ≤ z) (hz_ub : (4⁻¹ : ℝ) ^ m * z ≤ 1)
    (hs : sawtooth (3 * m - 1) ((4⁻¹ : ℝ) ^ m * z) = s) :
    evalScalar (sqrNet 3 (prdDelta 3 (10 * (4⁻¹ : ℝ) ^ m))) relu
        (inDim_sqrNet _ _) (outDim_sqrNet _ _) z =
      z ^ 2 + (2 / 5 : ℝ) * (10 * (4⁻¹ : ℝ) ^ m) * (s - s ^ 2) := by
  have hprd : prdDelta 3 (10 * (4⁻¹ : ℝ) ^ m) = 2 * (4⁻¹ : ℝ) ^ m := by
    rw [prdDelta_def]; norm_num; ring
  have hsqr : sqrDelta 3 (2 * (4⁻¹ : ℝ) ^ m) = 2 * (4⁻¹ : ℝ) ^ (3 * m) := by
    rw [sqrDelta_def, show (-2 : ℝ) / (3 - 2) = (-2 : ℤ) by norm_num, Real.rpow_intCast,
      show (3 : ℝ) / (3 - 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
  have hinv : (2 * (4⁻¹ : ℝ) ^ (3 * m))⁻¹ = (2 : ℝ) ^ ((6 * (m : ℝ)) - 1) := by
    have h4 : ((4⁻¹ : ℝ) ^ (3 * m))⁻¹ = (2 : ℝ) ^ (6 * (m : ℝ)) := by
      rw [inv_pow, inv_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_natCast _ (3 * m), ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    rw [mul_inv, h4, Real.rpow_sub (by norm_num), Real.rpow_one]; ring
  have hphi : phiSteps (sqrDelta 3 (prdDelta 3 (10 * (4⁻¹ : ℝ) ^ m))) = 3 * m - 1 := by
    rw [hprd, hsqr, phiSteps_def, hinv, Real.logb_rpow (by norm_num) (by norm_num)]
    have hcast : ((3 * m - 1 : ℕ) : ℝ) = 3 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; push_cast; ring
    have hceil : ⌈1 / 2 * (6 * (m : ℝ) - 1) - 1⌉₊ = 3 * m - 1 := by
      rw [Nat.ceil_eq_iff (by omega)]; constructor <;>
        [rw [Nat.cast_sub (by omega), hcast]; rw [hcast]] <;> linarith
    rw [hceil, max_eq_right (by omega)]
  have hα : sqrAlpha 3 (prdDelta 3 (10 * (4⁻¹ : ℝ) ^ m)) = (4⁻¹ : ℝ) ^ m := by
    rw [hprd, sqrAlpha_def, show (1 : ℝ) / (3 - 2) = 1 by norm_num, Real.rpow_one]; ring
  have hK1 : 1 ≤ 3 * m - 1 := by omega
  rw [evalScalar_sqrNet, evalScalar_phiEpsNet_eq, evalScalar_phiEpsNet_eq, hphi, hα]
  have hneg : evalScalar (phiKNet (3 * m - 1)) relu (inDim_phiKNet _) (outDim_phiKNet _)
      (-(4⁻¹ : ℝ) ^ m * z) = 0 := by
    rcases eq_or_lt_of_le hz0 with rfl | hzpos
    · rw [mul_zero, evalScalar_phiKNet_zero hK1]
    · have hlt : -(4⁻¹ : ℝ) ^ m * z < 0 := by
        have h4pos : (0 : ℝ) < (4⁻¹ : ℝ) ^ m := by positivity
        nlinarith
      rw [evalScalar_phiKNet_outside hK1 (fun h ↦ by linarith [h.1]),
        relu_eq_zero_of_nonpos hlt.le]
  have hyIcc : (4⁻¹ : ℝ) ^ m * z ∈ Icc (0 : ℝ) 1 := ⟨by positivity, hz_ub⟩
  have hpos := yarotsky_sum_sub_sq (3 * m - 1) hyIcc; rw [hs] at hpos
  rw [hneg, add_zero, evalScalar_phiKNet_eq_on_Icc hK1 hyIcc,
    show (4⁻¹ : ℝ) ^ m * z - ∑ k ∈ Finset.range (3 * m - 1),
        (4⁻¹ : ℝ) ^ (k + 1) * sawtooth (k + 1) ((4⁻¹ : ℝ) ^ m * z) =
      ((4⁻¹ : ℝ) ^ m * z) ^ 2 + (4⁻¹ : ℝ) ^ (3 * m - 1) * (s - s ^ 2) by linarith]
  have hscale : ((4⁻¹ : ℝ) ^ m)⁻¹ ^ 2 * (4⁻¹ : ℝ) ^ (3 * m - 1) =
      (2 / 5 : ℝ) * (10 * (4⁻¹ : ℝ) ^ m) := by
    have h1 : (4⁻¹ : ℝ) ^ (3 * m - 1) = ((4⁻¹ : ℝ) ^ m) ^ 2 * (4⁻¹ : ℝ) ^ (m - 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [h1, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 (by positivity)),
      show (4⁻¹ : ℝ) ^ m = (4⁻¹ : ℝ) ^ (m - 1 + 1) by congr 1; omega, pow_succ]; ring
  have hsq : ((4⁻¹ : ℝ) ^ m)⁻¹ ^ 2 * ((4⁻¹ : ℝ) ^ m * z) ^ 2 = z ^ 2 := by
    field_simp [show (4⁻¹ : ℝ) ^ m ≠ 0 by positivity]
  linear_combination (s - s ^ 2) * hscale + hsq

private lemma sawtooth_quarter_at {m : ℕ} (hm : 2 ≤ m) :
    sawtooth (3 * m - 1) ((4⁻¹ : ℝ) ^ m) = 0 ∧
    sawtooth (3 * m - 1) ((4⁻¹ : ℝ) ^ m * (1 / 3)) = 2 / 3 ∧
    sawtooth (3 * m - 1) ((4⁻¹ : ℝ) ^ m * (2 / 3)) = 2 / 3 ∧
    sawtooth (3 * m - 1) ((4⁻¹ : ℝ) ^ m * (4 / 3)) = 2 / 3 := by
  have ht23 : tentMap (2 / 3) = 2 / 3 := by norm_num [tentMap_def, relu_def]
  have ht13 : tentMap (1 / 3) = 2 / 3 := by norm_num [tentMap_def, relu_def]
  have ht1 : tentMap 1 = 0 := by norm_num [tentMap_def, relu_def]
  have ht0 : tentMap 0 = 0 := by norm_num [tentMap_def, relu_def]
  have h4 : (4⁻¹ : ℝ) ^ m = (2⁻¹ : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
  have h4' : (4⁻¹ : ℝ) ^ m * (4 / 3) = (2 / 3) * (2⁻¹ : ℝ) ^ (2 * m - 1) := by
    rw [h4, show (2⁻¹ : ℝ) ^ (2 * m) = (2⁻¹ : ℝ) ^ (2 * m - 1 + 1) by congr 1; omega, pow_succ]
    ring
  have hstep : ∀ {r k : ℕ} {w v : ℝ}, 3 * m - 1 = k + r → w ∈ Icc (0 : ℝ) 1 →
      tentMap^[k] w = v → sawtooth (3 * m - 1) (w * (2⁻¹ : ℝ) ^ r) = v := fun hk hw hv ↦ by
    rw [sawtooth_def, hk, Function.iterate_add_apply, tentMap_iterate_mul_half_pow _ hw, hv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [one_mul, h4] using hstep (r := 2 * m) (k := m - 1) (w := 1) (by omega)
      ⟨zero_le_one, le_rfl⟩ (by rw [show m - 1 = (m - 2) + 1 by omega,
        Function.iterate_add_apply, Function.iterate_one, ht1, Function.iterate_fixed ht0])
  · simpa [mul_comm, h4] using hstep (r := 2 * m) (k := m - 1) (w := 1 / 3) (by omega)
      ⟨by norm_num, by norm_num⟩ (by rw [show m - 1 = (m - 2) + 1 by omega,
        Function.iterate_add_apply, Function.iterate_one, ht13, Function.iterate_fixed ht23])
  · simpa [mul_comm, h4] using hstep (r := 2 * m) (k := m - 1) (w := 2 / 3) (by omega)
      ⟨by norm_num, by norm_num⟩ (Function.iterate_fixed ht23 _)
  · rw [h4']; exact hstep (r := 2 * m - 1) (k := m) (w := 2 / 3) (by omega)
      ⟨by norm_num, by norm_num⟩ (Function.iterate_fixed ht23 _)

private lemma quarter_pow_le_sixteenth {m : ℕ} (hm : 2 ≤ m) : (4⁻¹ : ℝ) ^ m ≤ 1 / 16 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_add]; have : (4⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith

/-- Exact evaluation of `pwrNet 3 (10 * (4⁻¹) ^ m) 1` at `1 / 3` (`m ≥ 2`): equals `1 / 3`. -/
theorem evalScalar_pwrNet_one_one_third {m : ℕ} (hm : 2 ≤ m) :
    evalScalar (pwrNet 3 (10 * (4⁻¹ : ℝ) ^ m) 1) relu
      (inDim_pwrNet _ _ _) (outDim_pwrNet _ _ _) (1 / 3) = 1 / 3 := by
  have hq16 := quarter_pow_le_sixteenth hm; obtain ⟨h1, h2, _, h4⟩ := sawtooth_quarter_at hm
  rw [evalScalar_pwrNet_succ, evalScalar_pwrNet_zero, evalBin_prdNet,
    show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num,
    evalScalar_sqrNet_three_prdDelta_at hm (by norm_num) (by linarith) h4,
    evalScalar_sqrNet_three_prdDelta_at hm (by norm_num) (by linarith) h2,
    evalScalar_sqrNet_three_prdDelta_at hm (by norm_num) (by simpa using hq16.trans (by norm_num))
      (by simpa using h1)]; ring

/-- Exact evaluation of `pwrNet 3 (10 * (4⁻¹) ^ m) 2` at `1 / 3` (`m ≥ 2`):
equals `1 / 9 - (2 / 45) * (10 * (4⁻¹) ^ m)`. -/
theorem evalScalar_pwrNet_two_one_third {m : ℕ} (hm : 2 ≤ m) :
    evalScalar (pwrNet 3 (10 * (4⁻¹ : ℝ) ^ m) 2) relu
      (inDim_pwrNet _ _ _) (outDim_pwrNet _ _ _) (1 / 3) =
      (1 / 9 : ℝ) - (2 / 45 : ℝ) * (10 * (4⁻¹ : ℝ) ^ m) := by
  have hq16 := quarter_pow_le_sixteenth hm; obtain ⟨_, h2, h3, _⟩ := sawtooth_quarter_at hm
  rw [evalScalar_pwrNet_succ, evalScalar_pwrNet_one_one_third hm, evalBin_prdNet,
    show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num,
    evalScalar_sqrNet_three_prdDelta_at hm (by norm_num) (by linarith) h3,
    evalScalar_sqrNet_three_prdDelta_at hm (by norm_num) (by linarith) h2]; ring

/-- Exact approximation error of `pwrNet 3 (10 * (4⁻¹) ^ m) 2` at `x = 1 / 3` (`m ≥ 2`). -/
theorem abs_sq_sub_evalScalar_pwrNet_two_one_third {m : ℕ} (hm : 2 ≤ m) :
    |(1 / 3 : ℝ) ^ 2 - evalScalar (pwrNet 3 (10 * (4⁻¹ : ℝ) ^ m) 2) relu
      (inDim_pwrNet _ _ _) (outDim_pwrNet _ _ _) (1 / 3)| =
      (2 / 45 : ℝ) * (10 * (4⁻¹ : ℝ) ^ m) := by
  rw [evalScalar_pwrNet_two_one_third hm,
    show (1 / 3 : ℝ) ^ 2 - ((1 / 9 : ℝ) - (2 / 45 : ℝ) * (10 * (4⁻¹ : ℝ) ^ m)) =
      (2 / 45 : ℝ) * (10 * (4⁻¹ : ℝ) ^ m) by ring, abs_of_nonneg (by positivity)]

/-- Any function bounded below by `c * (10 * 4⁻¹ ^ m)` (`c > 0`, `m ≥ 2`) fails to be `O(ε ^ p)`
as `ε → 0⁺` for every exponent `p > 1`. -/
theorem not_isBigO_rpow_of_linear_seq {f : ℝ → ℝ} {c p : ℝ} (hc : 0 < c) (hp : 1 < p)
    (hf : ∀ m : ℕ, 2 ≤ m → c * (10 * (4⁻¹ : ℝ) ^ m) ≤ |f (10 * (4⁻¹ : ℝ) ^ m)|) :
    ¬ (f =O[nhdsWithin 0 (Ioi 0)] fun ε ↦ ε ^ p) := by
  intro hO; obtain ⟨C, hC⟩ := hO.bound
  change {x | ‖f x‖ ≤ C * ‖x ^ p‖} ∈ nhdsWithin 0 (Ioi 0) at hC
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hC
  have hpow_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ (4 : ℝ) ^ k := fun k ↦ by
    induction k with | zero => norm_num | succ k ih => rw [pow_succ, Nat.cast_succ]; linarith
  have hp1 : 0 < p - 1 := by linarith
  let C' := max C 1; have hC' : 0 < C' := zero_lt_one.trans_le (le_max_right C 1)
  let η := min δ ((c / C') ^ ((1 : ℝ) / (p - 1)))
  have hη : 0 < η := lt_min hδ (Real.rpow_pos_of_pos (div_pos hc hC') _)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (10 / η))
  have hm2 : 2 ≤ m := by exact_mod_cast (lt_of_le_of_lt (le_max_left 2 (10 / η)) hm).le
  set ε := 10 * (4⁻¹ : ℝ) ^ m; have hεpos : 0 < ε := by dsimp only [ε]; positivity
  have hε_lt_η : ε < η := by
    have h1 : 10 / η < (4 : ℝ) ^ m := by
      linarith [lt_of_le_of_lt (le_max_right 2 (10 / η)) hm, hpow_ge m]
    dsimp only [ε]; rw [inv_pow]
    exact (mul_inv_lt_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hη).mp h1)
  have hbnd : ‖f ε‖ ≤ C * ‖ε ^ p‖ := hsub ⟨by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hεpos]
    exact hε_lt_η.trans_le (min_le_left _ _), hεpos⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hεpos p)] at hbnd
  have hlow : c * ε ≤ C' * (ε * ε ^ (p - 1)) := by
    have h1 := ((hf m hm2).trans hbnd).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
    change c * ε ≤ C' * (ε ^ p) at h1
    rwa [show ε ^ p = ε * ε ^ (p - 1) by
      rw [← Real.rpow_one_add' hεpos.le (by linarith)]; congr 1; ring] at h1
  have hc_le : c ≤ C' * ε ^ (p - 1) := le_of_mul_le_mul_right (hlow.trans_eq (by ring)) hεpos
  have hε_rpow_lt : ε ^ (p - 1) < c / C' := by
    have hlt := Real.rpow_lt_rpow hεpos.le (hε_lt_η.trans_le (min_le_right _ _)) hp1
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one] at hlt
  linarith [(lt_div_iff₀' hC').mp hε_rpow_lt]

/-- Counterexample refuting `O(ε ^ (2 * q * (n - 1)))` at `q = 3`, `n = 2`, `x = 1 / 3`. -/
theorem not_isBigO_pwrNet_two_sub_sq :
    ¬ ((fun ε ↦ |(1 / 3 : ℝ) ^ 2 -
        evalScalar (pwrNet 3 ε 2) relu (inDim_pwrNet 3 ε 2) (outDim_pwrNet 3 ε 2) (1 / 3)|) =O[
          nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ (2 * (3 : ℝ) * ((2 : ℝ) - 1)))) := by
  refine not_isBigO_rpow_of_linear_seq (c := 2 / 45) (by norm_num) (by norm_num) fun m hm ↦ ?_
  rw [abs_abs, abs_sq_sub_evalScalar_pwrNet_two_one_third hm]

/-! ### Reusable Parameter Bound for Polynomial and Trigonometric Networks -/

private lemma poly_width_sq_le_four_pow :
    ∀ {m : ℕ}, 1 ≤ m → m * (m ^ 2 + 23 * m + 3) ^ 2 ≤ 120 * (m + 1) * (4 ^ (m + 1) - 1)
  | 0, hm => by omega
  | 1, _ => by decide | 2, _ => by decide | 3, _ => by decide
  | k + 4, _ => by
    have ih := poly_width_sq_le_four_pow (m := k + 3) (by omega)
    have hstep1 : (k + 4) * ((k + 4) ^ 2 + 23 * (k + 4) + 3) ^ 2 ≤
        4 * ((k + 3) * ((k + 3) ^ 2 + 23 * (k + 3) + 3) ^ 2) := by
      have ha : 2 * (k + 4) ≤ 3 * (k + 3) := by omega
      have hb : 2 * ((k + 4) ^ 2 + 23 * (k + 4) + 3) ≤
          3 * ((k + 3) ^ 2 + 23 * (k + 3) + 3) := by nlinarith
      have : 8 * ((k + 4) * ((k + 4) ^ 2 + 23 * (k + 4) + 3) ^ 2) =
          (2 * (k + 4)) * (2 * ((k + 4) ^ 2 + 23 * (k + 4) + 3)) ^ 2 := by ring
      have : (3 * (k + 3)) * (3 * ((k + 3) ^ 2 + 23 * (k + 3) + 3)) ^ 2 =
          27 * ((k + 3) * ((k + 3) ^ 2 + 23 * (k + 3) + 3) ^ 2) := by ring
      have := Nat.mul_le_mul ha (Nat.pow_le_pow_left hb 2); omega
    have hstep2 : 4 * (120 * (k + 4) * (4 ^ (k + 4) - 1)) ≤ 120 * (k + 5) * (4 ^ (k + 5) - 1) := by
      have hp : 1 ≤ 4 ^ (k + 4) := Nat.one_le_pow _ _ (by decide)
      rw [show 4 ^ (k + 5) = 4 * 4 ^ (k + 4) by rw [pow_succ']]
      zify [hp, show 1 ≤ 4 * 4 ^ (k + 4) by omega]; nlinarith
    exact hstep1.trans ((Nat.mul_le_mul_left 4 ih).trans hstep2)

/-- Parameter count upper bound for any scalar-to-scalar `ANN` matching the depth of
`pwrNet q ε m` (`1 ≤ m`) with maximum hidden width at most `m ^ 2 + 23 * m + 2`. -/
theorem paramCount_le_sum_pwr_bound (Φ : ANN) {m : ℕ} (hm : 1 ≤ m) {q ε : ℝ}
    (hε : 0 < ε) (hq : 2 < q) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    (hL : Φ.length = (pwrNet q ε m).length)
    (hw : Φ.maxHiddenWidth ≤ m ^ 2 + 23 * m + 2) :
    (Φ.paramCount : ℝ) ≤
      ((m : ℝ) + 1) *
        ((4 : ℝ) ^ ((m : ℝ) + 3 / 2) +
          (((4 : ℝ) ^ (m + 1) - 1) / 3) *
            ((360 * q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q + 1) + 372)) := by
  set d := (prdNet q ε).length - 1
  have hd1 : 1 ≤ d := by have := two_le_length_prdNet q ε; dsimp only [d]; omega
  have hmd1 : 1 ≤ m * d := Nat.mul_pos hm hd1
  have hhh : 1 ≤ Φ.hiddenLength := by
    rw [hiddenLength_def, hL, length_pwrNet]; change 1 ≤ m * d + 1 - 1; omega
  have hp_nat : Φ.paramCount ≤ m * d * (m ^ 2 + 23 * m + 3) ^ 2 := by
    have hbase := paramCount_le_of_maxHiddenWidth Φ hout hhh
    rw [hin, hiddenLength_def, hL, length_pwrNet] at hbase
    change Φ.paramCount ≤ Φ.maxHiddenWidth * 2 +
      (Φ.maxHiddenWidth ^ 2 + Φ.maxHiddenWidth) * (m * d + 1 - 1 - 1) +
        (Φ.maxHiddenWidth + 1) at hbase
    rw [Nat.add_sub_cancel] at hbase; set B := m ^ 2 + 23 * m + 2
    have : Φ.maxHiddenWidth ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hw 2
    have : (Φ.maxHiddenWidth ^ 2 + Φ.maxHiddenWidth) * (m * d - 1) ≤
        (B ^ 2 + B) * (m * d - 1) := Nat.mul_le_mul_right _ (by omega)
    have hB_step : B * 2 + (B ^ 2 + B) * (m * d - 1) + (B + 1) ≤ m * d * (B + 1) ^ 2 := by
      have : 1 ≤ B := by dsimp only [B]; omega
      set k := m * d - 1; rw [show m * d = k + 1 by omega]; nlinarith
    have hmid : Φ.maxHiddenWidth * 2 + (Φ.maxHiddenWidth ^ 2 + Φ.maxHiddenWidth) * (m * d - 1) +
        (Φ.maxHiddenWidth + 1) ≤ B * 2 + (B ^ 2 + B) * (m * d - 1) + (B + 1) := by
      have : Φ.maxHiddenWidth * 2 ≤ B * 2 := by omega
      have : Φ.maxHiddenWidth + 1 ≤ B + 1 := by omega
      omega
    exact hbase.trans (hmid.trans hB_step)
  have hp_real : (Φ.paramCount : ℝ) ≤ (120 * (m + 1) * (4 ^ (m + 1) - 1) : ℕ) * (d : ℝ) := by
    have h1 : (Φ.paramCount : ℝ) ≤ ((m * (m ^ 2 + 23 * m + 3) ^ 2 : ℕ) : ℝ) * (d : ℝ) := by
      exact_mod_cast (by simpa [Nat.mul_right_comm] using hp_nat :
        Φ.paramCount ≤ (m * (m ^ 2 + 23 * m + 3) ^ 2) * d)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast poly_width_sq_le_four_pow hm) (Nat.cast_nonneg d))
  have hd_le : (d : ℝ) ≤ (q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q + 1) := by
    have := length_prdNet_le_max hε hq
    have : 0 < q / (q - 2) := div_pos (by linarith) (by linarith)
    dsimp only [d]; rw [Nat.cast_sub (prdNet q ε).one_le_length]; linarith
  have h1pos : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1pos] at hp_real; push_cast at hp_real
  have h4pos : (1 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by exact_mod_cast h1pos
  have h4sub : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1) - 1 := sub_nonneg.mpr h4pos
  have hmul_d : 120 * ((m : ℝ) + 1) * ((4 : ℝ) ^ (m + 1) - 1) * (d : ℝ) ≤
      ((m : ℝ) + 1) * ((((4 : ℝ) ^ (m + 1) - 1) / 3) *
        ((360 * q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q + 1))) := by
    have : 0 ≤ 120 * ((m : ℝ) + 1) * ((4 : ℝ) ^ (m + 1) - 1) := by positivity
    exact (mul_le_mul_of_nonneg_left hd_le this).trans_eq (by ring)
  have : 0 ≤ ((m : ℝ) + 1) * (4 : ℝ) ^ ((m : ℝ) + 3 / 2) := by positivity
  have : 0 ≤ ((m : ℝ) + 1) * ((((4 : ℝ) ^ (m + 1) - 1) / 3) * 372) := by positivity
  linarith

end Papers.arxiv_2402_01058
