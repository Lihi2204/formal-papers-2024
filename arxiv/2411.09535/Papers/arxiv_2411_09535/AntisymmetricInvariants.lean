module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   Christian Hilbe, "Adaptive dynamics of direct reciprocity with N rounds of memory",
   arXiv:2411.09535 (v2), https://arxiv.org/abs/2411.09535v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09535.ActionPlayerSymmetries
public import Papers.arxiv_2411_09535.Defs
public import Papers.arxiv_2411_09535.ModelAndMarkov
public import Papers.arxiv_2411_09535.Z2SymmetryDynamics
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# $J_N^2$ Eigenspaces, Column Symmetries, and Anti-Symmetric Invariants (Section 5)

This module formalizes the linear-algebraic structure and invariant gradient orthogonality of
Section 5 of `arXiv:2411.09535v2` under standard Lean axioms:

* **Lemma 5.6 (`st: matrix J eigenvalues`, `main.tex:1747-1816`)**: exact dimensions
  $2^{2N-1} - 2^{N-1}$ and $2^{2N-1} + 2^{N-1}$ of the $-1$ and $+1$ eigenspaces of $J_N^2$,
  together with the recursive block eigenvector construction `blockStack4`.
* **Lemmas 5.7–5.8 & Observation 5.9 (`main.tex:1820-1944`)**: degeneracy and conjugation of
  $(\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathbf{p}), \phi)$, column-permutation action of $J_N^2$
  with repaired 0-based boundary index formulas and an explicit $N = 2$ counterexample to literal
  Eq. (5.5), and $-1$-eigenvector column differences.
* **Proposition 5.5 (`st: invariants of the skew symmetric`, `main.tex:1732-2043`)**: gradient
  orthogonality $\langle \nabla (p_{CD\, I} - p_{DC\, I}), \mathrm{desingAntisymmField} \rangle
  = 0$ for all $N \ge 1$, all $\mathbf{f} \in \mathbb{R}^{2^{2N}}$, and all same-decision suffixes
  $I$, proved via the $W_+ \oplus W_-$ decomposition $E = E_1 + E_2$ ($\det M_1 = \det M_2 = 0$).
-/

public section

namespace Papers.arxiv_2411_09535

open Matrix BigOperators

/-! ### Lemma 5.6: Fixed Points of $\bar{i}$ and Eigenspace Dimensions of $J_N^2$ -/

private theorem two_pow_two_mul_succ_nat (n : ℕ) :
    2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by rw [Nat.mul_add, pow_add]; ring

private theorem two_pow_pred_mul_two {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ']

private theorem roundPair_succ_zero_nat (n : ℕ) (i : Fin (2 ^ (2 * (n + 1)))) :
    roundPair (n + 1) i 0 = (splitOldestRound n i).1 := by
  apply Fin.ext; rw [val_roundPair, splitOldestRound_fst_val, Nat.add_sub_cancel, Fin.val_zero,
    Nat.sub_zero, show (4 : ℕ) ^ n = 2 ^ (2 * n) by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]]
  have hi : i.val < 4 * 2 ^ (2 * n) := by simpa [two_pow_two_mul_succ_nat] using i.isLt
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by linarith))

private theorem roundPair_succ_succ_nat (n : ℕ) (i : Fin (2 ^ (2 * (n + 1)))) (k : Fin n) :
    roundPair (n + 1) i k.succ = roundPair n (splitOldestRound n i).2 k := by
  apply Fin.ext; rw [val_roundPair, val_roundPair, splitOldestRound_snd_val,
    show n + 1 - 1 - k.succ.val = n - 1 - k.val by rw [Fin.val_succ]; have := k.isLt; omega,
    show (4 : ℕ) ^ (n - 1 - k.val) = 2 ^ (2 * (n - 1 - k.val)) by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]]
  let B := 2 ^ (2 * (n - 1 - k.val))
  obtain ⟨K, hK⟩ : 4 * B ∣ 2 ^ (2 * n) := by
    rw [show 4 * B = 2 ^ (2 * (n - 1 - k.val + 1)) from (two_pow_two_mul_succ_nat _).symm]
    exact Nat.pow_dvd_pow 2 (by have := k.isLt; omega)
  have hx : i.val = (i.val % 2 ^ (2 * n)) + ((i.val / 2 ^ (2 * n)) * K * 4) * B := calc
    i.val = 2 ^ (2 * n) * (i.val / 2 ^ (2 * n)) + i.val % 2 ^ (2 * n) :=
      (Nat.div_add_mod _ _).symm
    _ = (4 * B * K) * (i.val / 2 ^ (2 * n)) + i.val % 2 ^ (2 * n) := by rw [hK]
    _ = _ := by ring
  conv_lhs => rw [hx]
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]

private theorem swapCDDC_eq_self_iff (d : Fin 4) : swapCDDC d = d ↔ d = 0 ∨ d = 3 := by
  fin_cases d <;> simp

private theorem dualState_succ_eq_self_iff (n : ℕ) (r : Fin (2 ^ (2 * (n + 1)))) :
    dualState (n + 1) r = r ↔ swapCDDC (splitOldestRound n r).1 = (splitOldestRound n r).1 ∧
      dualState n (splitOldestRound n r).2 = (splitOldestRound n r).2 := by
  constructor
  · intro h; have h' := congrArg (splitOldestRound n) h
    rw [dualState_succ, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.prodCongr_apply] at h'; exact Prod.ext_iff.mp h'
  · rintro ⟨h1, h2⟩; rw [dualState_succ, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.prodCongr_apply, show Prod.map swapCDDC (dualState n) (splitOldestRound n r) =
        splitOldestRound n r from Prod.ext h1 h2]
    exact (splitOldestRound n).symm_apply_apply r

/-- A history index `r` is fixed by the player-swap involution `dualState M` if and only if
both players chose the same action (`CC` or `DD`) in every round (`main.tex:1735`). -/
theorem dualState_eq_self_iff_isSameDecisionHistory (M : ℕ) (r : Fin (2 ^ (2 * M))) :
    dualState M r = r ↔ IsSameDecisionHistory M r := by
  induction M with
  | zero =>
    rw [isSameDecisionHistory_iff]
    exact ⟨fun _ k ↦ Fin.elim0 k, fun _ ↦ by rw [dualState_zero]; rfl⟩
  | succ n ih =>
    rw [isSameDecisionHistory_iff, dualState_succ_eq_self_iff, swapCDDC_eq_self_iff, ih,
      isSameDecisionHistory_iff]
    refine ⟨fun ⟨h0, htail⟩ k ↦ ?_, fun hall ↦
      ⟨by simpa [roundPair_succ_zero_nat] using hall 0,
       fun m ↦ by simpa [roundPair_succ_succ_nat] using hall m.succ⟩⟩
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
    · simpa [roundPair_succ_zero_nat] using h0
    · simpa [roundPair_succ_succ_nat] using htail m

/-- Exactly $2^N$ histories in `Fin (2 ^ (2 * N))` are fixed by `dualState N`
(`main.tex:1845`). -/
theorem card_dualState_fixed (N : ℕ) :
    (Finset.univ.filter fun i : Fin (2 ^ (2 * N)) ↦ dualState N i = i).card = 2 ^ N := by
  induction N with
  | zero => simp [dualState_zero]
  | succ n ih =>
    let F_s := Finset.univ.filter fun i : Fin (2 ^ (2 * (n + 1))) ↦ dualState (n + 1) i = i
    let F_n := Finset.univ.filter fun r : Fin (2 ^ (2 * n)) ↦ dualState n r = r
    let e : {i // i ∈ F_s} ≃ ({d : Fin 4 // d = 0 ∨ d = 3} × {r // r ∈ F_n}) :=
      { toFun := fun ⟨i, hi⟩ ↦
          have hp := (dualState_succ_eq_self_iff n i).mp (Finset.mem_filter.mp hi).2
          ⟨⟨(splitOldestRound n i).1, (swapCDDC_eq_self_iff _).mp hp.1⟩,
           ⟨(splitOldestRound n i).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩⟩
        invFun := fun ⟨⟨d, hd⟩, ⟨r, hr⟩⟩ ↦ ⟨(splitOldestRound n).symm (d, r),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [dualState_succ_eq_self_iff, Equiv.apply_symm_apply]
            exact ⟨(swapCDDC_eq_self_iff d).mpr hd, (Finset.mem_filter.mp hr).2⟩⟩⟩
        left_inv := fun ⟨i, _⟩ ↦ Subtype.ext ((splitOldestRound n).symm_apply_apply i)
        right_inv := fun ⟨⟨d, _⟩, ⟨r, _⟩⟩ ↦ by ext <;> simp [Equiv.apply_symm_apply] }
    have hc := Fintype.card_congr e; simp only [Fintype.card_coe, Fintype.card_prod] at hc
    exact show F_s.card = 2 ^ (n + 1) by
      rw [hc, show Fintype.card {d : Fin 4 // d = 0 ∨ d = 3} = 2 by decide, ih, pow_succ']

/-- Exactly $2^{2N - 1} - 2^{N - 1}$ ordered pairs `{i | i < dualState N i}` exist for
$N \ge 1$ (`main.tex:1941`). -/
theorem card_dualState_lt {N : ℕ} (hN : 1 ≤ N) :
    (Finset.univ.filter fun i : Fin (2 ^ (2 * N)) ↦ i < dualState N i).card =
      2 ^ (2 * N - 1) - 2 ^ (N - 1) := by
  let S_eq := Finset.univ.filter fun i : Fin (2 ^ (2 * N)) ↦ dualState N i = i
  let S_lt := Finset.univ.filter fun i : Fin (2 ^ (2 * N)) ↦ i < dualState N i
  let S_gt := Finset.univ.filter fun i : Fin (2 ^ (2 * N)) ↦ dualState N i < i
  have hgt_eq : S_gt.card = S_lt.card := Finset.card_bij (fun i _ ↦ dualState N i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [dualState_involutive]; exact (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ (dualState N).injective h)
    (fun b hb ↦ ⟨dualState N b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [dualState_involutive]; exact (Finset.mem_filter.mp hb).2⟩, dualState_involutive N b⟩)
  have hpart : (S_eq ∪ S_lt ∪ S_gt) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S_eq, S_lt, S_gt]; rcases lt_trichotomy i (dualState N i) with h | h | h <;> tauto
  have hd1 : Disjoint S_eq S_lt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.ne h1.symm
  have hd2 : Disjoint (S_eq ∪ S_lt) S_gt := Finset.disjoint_left.mpr fun i hi hgt ↦ by
    rcases Finset.mem_union.mp hi with h | h <;>
      [exact (Finset.mem_filter.mp hgt).2.ne (Finset.mem_filter.mp h).2;
       exact (Finset.mem_filter.mp hgt).2.asymm (Finset.mem_filter.mp h).2]
  have hsum : S_eq.card + S_lt.card + S_gt.card = 2 ^ (2 * N) := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hpart,
      Finset.card_univ, Fintype.card_fin]
  have hpow1 := two_pow_pred_mul_two (show 1 ≤ 2 * N by omega)
  have hpow2 := two_pow_pred_mul_two hN
  have hle : 2 ^ (N - 1) ≤ 2 ^ (2 * N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hfix : S_eq.card = 2 ^ N := card_dualState_fixed N
  have hmul : 2 * S_lt.card = 2 * (2 ^ (2 * N - 1) - 2 ^ (N - 1)) := by
    rw [Nat.mul_sub_left_distrib, ← hpow1, ← hpow2]; omega
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul

private theorem mem_ker_toLin'_add_id_iff (N : ℕ) (x : Fin (2 ^ (2 * N)) → ℝ) :
    x ∈ LinearMap.ker (Matrix.toLin' (playerSwapMatrix N) + LinearMap.id) ↔
      ∀ i, x (dualState N i) = -x i := by
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg,
    funext_iff]; simp only [Matrix.toLin'_apply, playerSwapMatrix_mulVec_apply, Pi.neg_apply]

private theorem mem_ker_toLin'_sub_id_iff (N : ℕ) (x : Fin (2 ^ (2 * N)) → ℝ) :
    x ∈ LinearMap.ker (Matrix.toLin' (playerSwapMatrix N) - LinearMap.id) ↔
      ∀ i, x (dualState N i) = x i := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, funext_iff]
  simp only [Matrix.toLin'_apply, playerSwapMatrix_mulVec_apply]

private noncomputable def negVec (N : ℕ)
    (i : {i : Fin (2 ^ (2 * N)) // i < dualState N i}) : Fin (2 ^ (2 * N)) → ℝ :=
  Pi.single i.1 1 - Pi.single (dualState N i.1) 1

private noncomputable def posVec (N : ℕ)
    (i : {i : Fin (2 ^ (2 * N)) // i ≤ dualState N i}) : Fin (2 ^ (2 * N)) → ℝ :=
  if i.1 = dualState N i.1 then Pi.single i.1 1
  else Pi.single i.1 1 + Pi.single (dualState N i.1) 1

/-- **Lemma 5.6 (`Matrix.toLin'` form,
`main.tex:1747-1750`)**: the $-1$ and $+1$ eigenspaces of $J_N^2$ on `Fin (2 ^ (2 * N)) → ℝ`
have dimensions $2^{2N - 1} - 2^{N - 1}$ and $2^{2N - 1} + 2^{N - 1}$ for $N \ge 1$. -/
theorem finrank_playerSwap_toLin'_neg_and_pos {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (playerSwapMatrix N) + LinearMap.id)) =
        2 ^ (2 * N - 1) - 2 ^ (N - 1) ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (playerSwapMatrix N) - LinearMap.id)) =
        2 ^ (2 * N - 1) + 2 ^ (N - 1) := by
  let Wneg := LinearMap.ker (Matrix.toLin' (playerSwapMatrix N) + LinearMap.id)
  let Wpos := LinearMap.ker (Matrix.toLin' (playerSwapMatrix N) - LinearMap.id)
  let INeg := {i : Fin (2 ^ (2 * N)) // i < dualState N i}
  let IPos := {i : Fin (2 ^ (2 * N)) // i ≤ dualState N i}
  have hswap : ∀ k i : Fin (2 ^ (2 * N)), (dualState N k = i) ↔ (k = dualState N i) :=
    fun k i ↦ ⟨fun h ↦ by rw [← h, dualState_involutive], fun h ↦ by rw [h, dualState_involutive]⟩
  have hneg_mem : ∀ i : INeg, negVec N i ∈ Wneg := fun i ↦ (mem_ker_toLin'_add_id_iff N _).mpr
    fun k ↦ by
      simp only [negVec, Pi.sub_apply, Pi.single_apply, Equiv.apply_eq_iff_eq, hswap k i.1]
      by_cases ha : k = i.1 <;> by_cases hb : k = dualState N i.1 <;> simp [ha, hb]
  have hpos_mem : ∀ i : IPos, posVec N i ∈ Wpos := fun i ↦ (mem_ker_toLin'_sub_id_iff N _).mpr
    fun k ↦ by
      dsimp [posVec]; split_ifs with heq
      · simp only [Pi.single_apply, show (dualState N k = i.1) ↔ (k = i.1) by rw [hswap, ← heq]]
      · simp only [Pi.add_apply, Pi.single_apply, Equiv.apply_eq_iff_eq, hswap k i.1, add_comm]
  have hneg_li : LinearIndependent ℝ (negVec N) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i₀
    have hc0 := congr_fun hc i₀.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc0
    rw [Finset.sum_eq_single i₀] at hc0
    · simpa [negVec, Pi.single_apply, i₀.2.ne] using hc0
    · intro j _ hji; simp [negVec, show i₀.1 ≠ j.1 from fun h ↦ hji (Subtype.ext h.symm),
        show i₀.1 ≠ dualState N j.1 from fun h ↦
          lt_asymm (by simpa [h, dualState_involutive] using i₀.2) j.2]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hpos_li : LinearIndependent ℝ (posVec N) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i₀
    have hc0 := congr_fun hc i₀.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc0
    rw [Finset.sum_eq_single i₀] at hc0
    · dsimp [posVec] at hc0; split_ifs at hc0 with heq <;>
        [simpa [Pi.single_apply] using hc0; simpa [Pi.single_apply, Ne.symm heq] using hc0]
    · intro j _ hji; have h1 : i₀.1 ≠ j.1 := fun h ↦ hji (Subtype.ext h.symm)
      dsimp [posVec]; split_ifs with hj
      · simp [h1]
      · simp [h1, show i₀.1 ≠ dualState N j.1 from fun h ↦
          not_le_of_gt (lt_of_le_of_ne j.2 hj) (by simpa [h, dualState_involutive] using i₀.2)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hle_neg : Fintype.card INeg ≤ Module.finrank ℝ Wneg :=
    (finrank_span_eq_card hneg_li).symm ▸
      Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hneg_mem))
  have hle_pos : Fintype.card IPos ≤ Module.finrank ℝ Wpos :=
    (finrank_span_eq_card hpos_li).symm ▸
      Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hpos_mem))
  have hinf : Wpos ⊓ Wneg = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxp, hxn⟩; rw [Submodule.mem_bot]; ext i; simp only [Pi.zero_apply]
    linarith [(mem_ker_toLin'_sub_id_iff N x).mp hxp i, (mem_ker_toLin'_add_id_iff N x).mp hxn i]
  have hsup : Wpos ⊔ Wneg = ⊤ := by
    rw [eq_top_iff]; intro x _
    let xp : Fin (2 ^ (2 * N)) → ℝ := fun i ↦ (x i + x (dualState N i)) / 2
    let xn : Fin (2 ^ (2 * N)) → ℝ := fun i ↦ (x i - x (dualState N i)) / 2
    rw [show x = xp + xn from by ext i; simp only [xp, xn, Pi.add_apply]; ring]
    exact Submodule.add_mem_sup
      ((mem_ker_toLin'_sub_id_iff N xp).mpr fun i ↦ by simp [xp, dualState_involutive]; ring)
      ((mem_ker_toLin'_add_id_iff N xn).mpr fun i ↦ by simp [xn, dualState_involutive]; ring)
  have hdim_sum : Module.finrank ℝ Wpos + Module.finrank ℝ Wneg = 2 ^ (2 * N) := by
    have h := (Submodule.finrank_sup_add_finrank_inf_eq Wpos Wneg).symm
    rwa [hsup, hinf, finrank_top, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at h
  have hpow1 := two_pow_pred_mul_two (show 1 ≤ 2 * N by omega)
  have hle : 2 ^ (N - 1) ≤ 2 ^ (2 * N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcard_lt : Fintype.card INeg = 2 ^ (2 * N - 1) - 2 ^ (N - 1) :=
    (Fintype.card_subtype _).trans (card_dualState_lt hN)
  have hcard_le : Fintype.card IPos = 2 ^ (2 * N - 1) + 2 ^ (N - 1) := by
    rw [Fintype.card_subtype]
    have hpart : (Finset.univ.filter fun i : Fin (2 ^ (2 * N)) ↦ i ≤ dualState N i) =
        (Finset.univ.filter fun i ↦ dualState N i = i) ∪
          (Finset.univ.filter fun i ↦ i < dualState N i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      rw [le_iff_lt_or_eq, or_comm, eq_comm]
    rw [hpart, Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.ne h1.symm),
      card_dualState_fixed N, card_dualState_lt hN, two_pow_pred_mul_two hN]; omega
  set wp := Module.finrank ℝ Wpos; set wn := Module.finrank ℝ Wneg
  set a := 2 ^ (2 * N - 1); set b := 2 ^ (N - 1); omega

private theorem finrank_toEuclideanLin_add_smul_id (N : ℕ) (c : ℝ) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (playerSwapMatrix N) +
        c • LinearMap.id)) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (playerSwapMatrix N) +
        c • LinearMap.id)) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin (2 ^ (2 * N)) → ℝ)
  have hmap : Submodule.map e.toLinearMap
      (LinearMap.ker (Matrix.toEuclideanLin (playerSwapMatrix N) + c • LinearMap.id)) =
      LinearMap.ker (Matrix.toLin' (playerSwapMatrix N) + c • LinearMap.id) := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨v, hv, hvx⟩ ↦
        hvx ▸ by simpa [e, Matrix.ofLp_toLpLin] using congrArg WithLp.ofLp hv,
      fun hx ↦ ⟨e.symm x, WithLp.ofLp_injective 2 (by simpa [e, Matrix.ofLp_toLpLin] using hx),
        e.apply_symm_apply x⟩⟩
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-- **Lemma 5.6 (part 1, `main.tex:1747-1750`)**: the $-1$
eigenspace of $J_N^2$ on `StrategySpace N` has dimension $2^{2N - 1} - 2^{N - 1}$ for
$N \ge 1$. -/
theorem finrank_playerSwap_neg_one {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (playerSwapMatrix N) + LinearMap.id)) =
      2 ^ (2 * N - 1) - 2 ^ (N - 1) := by
  have h1 := finrank_toEuclideanLin_add_smul_id N 1; rw [one_smul, one_smul] at h1
  exact h1.trans (finrank_playerSwap_toLin'_neg_and_pos hN).1

/-- **Lemma 5.6 (part 2, `main.tex:1747-1750`)**: the $+1$
eigenspace of $J_N^2$ on `StrategySpace N` has dimension
$2^{2N} - 2^{2N - 1} + 2^{N - 1} = 2^{2N - 1} + 2^{N - 1}$ for $N \ge 1$. -/
theorem finrank_playerSwap_pos_one {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (playerSwapMatrix N) - LinearMap.id)) =
      2 ^ (2 * N) - 2 ^ (2 * N - 1) + 2 ^ (N - 1) := by
  have h1 := finrank_toEuclideanLin_add_smul_id N (-1)
  rw [neg_one_smul, ← sub_eq_add_neg, neg_one_smul, ← sub_eq_add_neg] at h1
  have h := h1.trans (finrank_playerSwap_toLin'_neg_and_pos hN).2
  have hpow1 := two_pow_pred_mul_two (show 1 ≤ 2 * N by omega)
  have hle : 2 ^ (2 * N - 1) ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by decide) (by omega); omega

/-- Block lifting used in the inductive proof of Lemma 5.6 (`main.tex:1755-1804`): assembling four
`StrategySpace N` blocks `(a, b, c, d)` into `StrategySpace (N + 1)`. -/
noncomputable def blockStack4 {N : ℕ} (a b c d : StrategySpace N) : StrategySpace (N + 1) :=
  toStrategy fun i ↦ ![a.ofLp, b.ofLp, c.ofLp, d.ofLp] (splitOldestRound N i).1
    (splitOldestRound N i).2

theorem blockStack4_def {N : ℕ} (a b c d : StrategySpace N) :
    blockStack4 a b c d = toStrategy fun i ↦
      ![a.ofLp, b.ofLp, c.ofLp, d.ofLp] (splitOldestRound N i).1
        (splitOldestRound N i).2 := by rfl

/-- Recursive eigenvector lifting identities from Lemma 5.6 (`main.tex:1755-1804`). -/
theorem playerSwap_blockStack4_eigenvectors {N : ℕ} {v w : StrategySpace N}
    (hv : matVec (playerSwapMatrix N) v = v) (hw : matVec (playerSwapMatrix N) w = -w) :
    matVec (playerSwapMatrix (N + 1)) (blockStack4 v 0 0 0) = blockStack4 v 0 0 0 ∧
      matVec (playerSwapMatrix (N + 1)) (blockStack4 0 v v 0) = blockStack4 0 v v 0 ∧
      matVec (playerSwapMatrix (N + 1)) (blockStack4 0 w (-w) 0) = blockStack4 0 w (-w) 0 ∧
      matVec (playerSwapMatrix (N + 1)) (blockStack4 0 0 0 v) = blockStack4 0 0 0 v ∧
      matVec (playerSwapMatrix (N + 1)) (blockStack4 w 0 0 0) = -blockStack4 w 0 0 0 ∧
      matVec (playerSwapMatrix (N + 1)) (blockStack4 0 w w 0) = -blockStack4 0 w w 0 ∧
      matVec (playerSwapMatrix (N + 1)) (blockStack4 0 v (-v) 0) = -blockStack4 0 v (-v) 0 ∧
      matVec (playerSwapMatrix (N + 1)) (blockStack4 0 0 0 w) = -blockStack4 0 0 0 w := by
  have hv' : ∀ r, v.ofLp (dualState N r) = v.ofLp r := fun r ↦ by
    simpa [matVec_apply, playerSwapMatrix_mulVec_apply] using congrArg (fun x ↦ x.ofLp r) hv
  have hw' : ∀ r, w.ofLp (dualState N r) = -w.ofLp r := fun r ↦ by
    simpa [matVec_apply, playerSwapMatrix_mulVec_apply] using congrArg (fun x ↦ x.ofLp r) hw
  have hd : ∀ i : Fin (2 ^ (2 * (N + 1))), splitOldestRound N (dualState (N + 1) i) =
      (swapCDDC (splitOldestRound N i).1, dualState N (splitOldestRound N i).2) := fun i ↦ by
    rw [dualState_succ, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.prodCongr_apply]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext i; simp only [matVec_apply, playerSwapMatrix_mulVec_apply, PiLp.neg_apply,
        blockStack4_def, toStrategy_apply, hd]
      rcases hx : (splitOldestRound N i).1 with ⟨k, hk⟩; interval_cases k <;> simp [hv', hw']

/-! ### Lemmas 5.7, 5.8 (+ Counterexample), and Observation 5.9 (`main.tex:1820-1944`) -/

/-- **Lemma 5.7(1a) (`main.tex:1820-1826`)**: for any $-1$-eigenvector $\phi$ of $J_N^2$,
$\det(\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathbf{p}), \phi) = 0$. -/
theorem pressDysonDet_eq_zero_of_playerSwap_neg {N : ℕ} (p : StrategySpace N)
    {φ : StrategySpace N} (hφ : matVec (playerSwapMatrix N) φ = -φ) :
    pressDysonDet N φ p p = 0 := by
  have h := pressDysonDet_swap N φ p p; rw [hφ, pressDysonDet_neg] at h; linarith

/-- **Lemma 5.7(1b) (`main.tex:1823`)**: the columns of
$(\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathbf{p}), \phi)$ are linearly dependent. -/
theorem not_linearIndependent_cols_pressDysonMatrix_of_playerSwap_neg {N : ℕ}
    (p : StrategySpace N) {φ : StrategySpace N} (hφ : matVec (playerSwapMatrix N) φ = -φ) :
    ¬ LinearIndependent ℝ (fun j i ↦ pressDysonMatrix N p p φ i j) := by
  have hdet : (pressDysonMatrix N p p φ).det = 0 := by
    rw [← pressDysonDet_def]; exact pressDysonDet_eq_zero_of_playerSwap_neg p hφ
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Fintype.linearIndependent_iff]; intro hli; apply hc0; ext j
  refine hli c ?_ j; ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hMc i

/-- **Lemma 5.7(2) (`main.tex:1824`)**: $J_N^2 (\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathbf{p}),
\phi) J_N^2 = (\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathbf{p}), -\phi)$. -/
theorem playerSwapMatrix_conj_pressDysonMatrix_neg {N : ℕ} (p : StrategySpace N)
    {φ : StrategySpace N} (hφ : matVec (playerSwapMatrix N) φ = -φ) :
    playerSwapMatrix N * pressDysonMatrix N p p φ * playerSwapMatrix N =
      pressDysonMatrix N p p (-φ) := by
  rw [pressDysonMatrix_conj_playerSwap, hφ]

private theorem mul_playerSwapMatrix_apply {N : ℕ}
    (M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) (i j : Fin (2 ^ (2 * N))) :
    (M * playerSwapMatrix N) i j = M i (dualState N j) := by
  rw [Matrix.mul_apply]
  have hiff : ∀ x, (dualState N x = j) ↔ (x = dualState N j) := fun x ↦
    ⟨fun h ↦ by rw [← h, dualState_involutive], fun h ↦ by rw [h, dualState_involutive]⟩
  simp [hiff]

/-- **Lemma 5.8 (`\label{st: permutation skew sym }`, `main.tex:1842-1845`)**: left multiplication
by $J_N^2$ sends column $j \ne \text{last}$ of $(\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathbf{p}),
\phi)$ to column $\bar{j}$, and multiplies column $\text{last}$ by $-1$. -/
theorem playerSwapMatrix_mul_pressDysonMatrix_neg {N : ℕ} (p : StrategySpace N)
    {φ : StrategySpace N} (hφ : matVec (playerSwapMatrix N) φ = -φ)
    (i j : Fin (2 ^ (2 * N))) :
    (playerSwapMatrix N * pressDysonMatrix N p p φ) i j =
      if j = lastState N then -pressDysonMatrix N p p φ i (lastState N)
      else pressDysonMatrix N p p φ i (dualState N j) := by
  have hmul : playerSwapMatrix N * pressDysonMatrix N p p φ =
      pressDysonMatrix N p p (-φ) * playerSwapMatrix N := by
    rw [← playerSwapMatrix_conj_pressDysonMatrix_neg p hφ, Matrix.mul_assoc, Matrix.mul_assoc,
      playerSwapMatrix_mul_self, Matrix.mul_one]
  rw [hmul, mul_playerSwapMatrix_apply]; split_ifs with hj
  · subst hj; simp [pressDysonMatrix_apply]
  · have hj' : dualState N j ≠ lastState N :=
      fun h ↦ hj ((dualState N).injective (by simpa using h))
    simp only [pressDysonMatrix_apply, hj', ↓reduceIte]

private theorem dualState_small (N : ℕ) (hN : 1 ≤ N) (d : Fin 4) (hd : d.val < 2 ^ (2 * N)) :
    (dualState N ⟨d.val, hd⟩).val = (swapCDDC d).val := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  induction m with
  | zero =>
    change (dualState 1 d).val = _; rw [dualState_one_apply]; fin_cases d <;> simp
  | succ k ih =>
    have hdk : d.val < 2 ^ (2 * (k + 1)) := lt_of_lt_of_le d.isLt
      (by rw [show (4 : ℕ) = 2 ^ 2 by rfl]; exact Nat.pow_le_pow_right (by decide) (by omega))
    have hpre : (⟨d.val, hd⟩ : Fin (2 ^ (2 * (k + 2)))) =
        prependOldestRound (Nat.succ_pos _) 0 ⟨d.val, hdk⟩ :=
      Fin.ext (by simp [val_prependOldestRound])
    rw [hpre, dualState_prependOldestRound, swapCDDC_zero, val_prependOldestRound, Fin.val_zero,
      zero_mul, zero_add]; exact ih (Nat.succ_pos k) hdk

/-- **Lemma 5.8 (repaired 0-based boundary index formulas, `main.tex:1846-1857`)**: for $N \ge 2$,
the exact boundary values of `dualState N` on `Fin (2 ^ (2 * N))`. -/
theorem dualState_boundary_indices {N : ℕ} (hN : 2 ≤ N) :
    let n := 2 ^ (2 * N)
    have h4 : 4 ≤ n := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl]; exact Nat.pow_le_pow_right (by decide) (by omega)
    dualState N ⟨0, by positivity⟩ = ⟨0, by positivity⟩ ∧
      dualState N ⟨1, by omega⟩ = ⟨2, by omega⟩ ∧
      dualState N ⟨2, by omega⟩ = ⟨1, by omega⟩ ∧
      dualState N ⟨3, by omega⟩ = ⟨3, by omega⟩ ∧
      dualState N ⟨n - 4, by omega⟩ = ⟨n - 4, by omega⟩ ∧
      dualState N ⟨n - 3, by omega⟩ = ⟨n - 2, by omega⟩ ∧
      dualState N ⟨n - 2, by omega⟩ = ⟨n - 3, by omega⟩ ∧
      dualState N ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  intro n h4; have hN1 : 1 ≤ N := by omega
  have ds : ∀ (a : Fin 4) (ha : a.val < n), (dualState N ⟨a.val, ha⟩).val = (swapCDDC a).val :=
    dualState_small N hN1
  have hrev : ∀ a k : ℕ, (ha : a < n) → (hk : k < n) → a = n - 1 - k →
      (dualState N ⟨a, ha⟩).val = n - 1 - (dualState N ⟨k, hk⟩).val := fun a k ha hk h ↦ by
    have hr := congrArg Fin.val (dualState_rev N ⟨k, hk⟩)
    have hfk : Fin.rev (⟨k, hk⟩ : Fin (2 ^ (2 * N))) = ⟨a, ha⟩ := Fin.ext <| by
      dsimp [n] at h; rw [Fin.val_rev]; change 2 ^ (2 * N) - (k + 1) = a; omega
    rw [hfk, Fin.val_rev] at hr
    rw [hr]; change 2 ^ (2 * N) - ((dualState N ⟨k, hk⟩).val + 1) = n - 1 - _; dsimp [n]; omega
  have h0 : (dualState N ⟨0, by positivity⟩).val = 0 := congrArg Fin.val (dualState_zero_state N)
  have h1 : (dualState N ⟨1, by omega⟩).val = 2 := by simpa using ds 1 (by omega)
  have h2 : (dualState N ⟨2, by omega⟩).val = 1 := by simpa using ds 2 (by omega)
  have h3 : (dualState N ⟨3, by omega⟩).val = 3 := by simpa using ds 3 (by omega)
  have hl : ∀ {k}, k < 4 → k < n := fun hk ↦ by dsimp [n] at h4 ⊢; omega
  have hr : ∀ {a} (ha : a < n) (k : ℕ) (hk : k < 4), a = n - 1 - k →
      (dualState N ⟨a, ha⟩).val = n - 1 - (dualState N ⟨k, hl hk⟩).val :=
    fun ha k hk h ↦ hrev _ k ha (hl hk) h
  exact ⟨Fin.ext h0, Fin.ext h1, Fin.ext h2, Fin.ext h3,
    Fin.ext (by dsimp only; rw [hr _ 3 (by omega) (by omega), h3]; omega),
    Fin.ext (by dsimp only; rw [hr _ 2 (by omega) (by omega), h2]; omega),
    Fin.ext (by dsimp only; rw [hr _ 1 (by omega) (by omega), h1]; omega),
    Fin.ext (by dsimp only; rw [hr _ 0 (by omega) (by omega), h0]; omega)⟩

/-- Explicit lookup table for `dualState 2` on `Fin 16`. -/
theorem dualState_two_apply (i : Fin (2 ^ (2 * 2))) :
    dualState 2 i = ![0, 2, 1, 3, 8, 10, 9, 11, 4, 6, 5, 7, 12, 14, 13, 15] i := by
  have hform : ∀ j : Fin (2 ^ (2 * 2)), (dualState 2 j).val =
      (swapCDDC ⟨j.val / 4, by have := j.isLt; omega⟩).val * 4 +
        (swapCDDC ⟨j.val % 4, by omega⟩).val := fun j ↦ by
    have hj : j = prependOldestRound (by decide : 1 ≤ 2)
        ⟨j.val / 4, by have := j.isLt; omega⟩ ⟨j.val % 4, by omega⟩ :=
      Fin.ext (by simp [val_prependOldestRound]; omega)
    have hm : ∀ d : Fin 4, (dualState 1 d).val = (swapCDDC d).val := fun d ↦ by
      rw [dualState_one_apply]; fin_cases d <;> simp
    conv_lhs => rw [hj, dualState_prependOldestRound, val_prependOldestRound]
    change (swapCDDC _).val * 2 ^ (2 * (2 - 1)) + (dualState 1 _).val = _; rw [hm]; rfl
  fin_cases i <;> (apply Fin.ext; rw [hform]; simp)

/-- **Counterexample to literal 1-based Eq. (5.5) (`main.tex:1855`)**: at $N = 2$ ($2^{2N} = 16$),
with 1-based column index $\mu(k) := (\bar{k}_0) + 1$ for $k_0 = k - 1$, literal Eq. (5.5) claims
$\mu(2^{2N} - 4) = 2^{2N} - 4$ ($\mu(12) = 12$) and $\mu(2^{2N} - 3) = \mu(2^{2N} - 2)$
($\mu(13) = \mu(14)$), whereas $\mu(12) = 8 \ne 12$, $\mu(13) = 13$, and $\mu(14) = 15 \ne 13$. -/
theorem counterexample_lemma5_8_literal_one_based :
    let μ : ℕ → ℕ := fun k ↦
      if hk : 1 ≤ k ∧ k ≤ 2 ^ (2 * 2) then (dualState 2 ⟨k - 1, by omega⟩).val + 1 else 0
    μ (2 ^ (2 * 2) - 4) ≠ 2 ^ (2 * 2) - 4 ∧ μ (2 ^ (2 * 2) - 3) ≠ μ (2 ^ (2 * 2) - 2) := by
  intro μ
  have hμ : ∀ k (hk : 1 ≤ k ∧ k ≤ 2 ^ (2 * 2)),
      μ k = (dualState 2 ⟨k - 1, by omega⟩).val + 1 := fun k hk ↦ dite_eq_left hk
  change μ 12 ≠ 12 ∧ μ 13 ≠ μ 14
  rw [hμ 12 (by decide), hμ 13 (by decide), hμ 14 (by decide)]
  simp only [dualState_two_apply]; decide

/-- **Observation 5.9 (`\label{st: observation skew symm eigenpairs}`, `main.tex:1934-1944`)**:
for $N \ge 1$ and $\phi$ with $J_N^2 \phi = -\phi$:
1. `dualState N` has order at most $2$ (every orbit has size $1$ or $2$);
2. there are $2^{2N - 1} - 2^{N - 1}$ unordered pairs $\{j, \bar{j}\}$ with $j < \bar{j}$;
3. every column difference $\mathbf{v}_j - \mathbf{v}_{\bar{j}}$ and the last column
   $\mathbf{v}_{\text{last}} = \phi$ lie in the $-1$ eigenspace of $J_N^2$. -/
theorem observation5_9_orbits_and_eigenvectors {N : ℕ} (hN : 1 ≤ N) (p : StrategySpace N)
    {φ : StrategySpace N} (hφ : matVec (playerSwapMatrix N) φ = -φ) :
    (∀ j, dualState N (dualState N j) = j) ∧
      (Finset.univ.filter fun j : Fin (2 ^ (2 * N)) ↦ j < dualState N j).card =
        2 ^ (2 * N - 1) - 2 ^ (N - 1) ∧
      (∀ j : Fin (2 ^ (2 * N)),
        playerSwapMatrix N *ᵥ
            (fun i ↦ pressDysonMatrix N p p φ i j -
              pressDysonMatrix N p p φ i (dualState N j)) =
          -(fun i ↦ pressDysonMatrix N p p φ i j -
              pressDysonMatrix N p p φ i (dualState N j))) ∧
      playerSwapMatrix N *ᵥ (fun i ↦ pressDysonMatrix N p p φ i (lastState N)) =
        -(fun i ↦ pressDysonMatrix N p p φ i (lastState N)) := by
  refine ⟨dualState_involutive N, card_dualState_lt hN, fun j ↦ ?_, ?_⟩
  · ext i; rw [playerSwapMatrix_mulVec_apply, Pi.neg_apply, neg_sub]
    have hmul := playerSwapMatrix_mul_pressDysonMatrix_neg p hφ
    have hm : ∀ k, (playerSwapMatrix N * pressDysonMatrix N p p φ) i k =
        pressDysonMatrix N p p φ (dualState N i) k := fun k ↦ by rw [Matrix.mul_apply]; simp
    by_cases hj : j = lastState N
    · subst hj; simp [dualState_lastState]
    · have hj' : dualState N j ≠ lastState N :=
        fun h ↦ hj ((dualState N).injective (by simpa using h))
      have hL := (hmul i j).symm.trans (hm j)
      have hR := (hmul i (dualState N j)).symm.trans (hm (dualState N j))
      simp only [hj, ↓reduceIte] at hL; simp only [hj', ↓reduceIte, dualState_involutive] at hR
      rw [← hL, ← hR]
  · ext i; have hmul := playerSwapMatrix_mul_pressDysonMatrix_neg p hφ i (lastState N)
    simp only [↓reduceIte, Matrix.mul_apply, playerSwapMatrix_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ] at hmul
    simpa [playerSwapMatrix_mulVec_apply] using hmul

/-! ### Proposition 5.5: $2^{N-1}$ Invariant Differences $p_{CD\, I} - p_{DC\, I}$ -/

/-- The invariant difference $G_I(\mathbf{p}) = p_{CD\,I} - p_{DC\,I}$ associated with an
$(N - 1)$-round same-decision suffix `I` ($N \ge 1$, `main.tex:1735-1736`). -/
def invDiff (N : ℕ) (hN : 1 ≤ N) (I : Fin (2 ^ (2 * (N - 1)))) (p : StrategySpace N) : ℝ :=
  p.ofLp (prependOldestRound hN 1 I) - p.ofLp (prependOldestRound hN 2 I)

theorem invDiff_def (N : ℕ) (hN : 1 ≤ N) (I : Fin (2 ^ (2 * (N - 1)))) (p : StrategySpace N) :
    invDiff N hN I p =
      p.ofLp (prependOldestRound hN 1 I) - p.ofLp (prependOldestRound hN 2 I) := by rfl

@[simp]
theorem invDiff_apply (N : ℕ) (hN : 1 ≤ N) (I : Fin (2 ^ (2 * (N - 1)))) (p : StrategySpace N) :
    invDiff N hN I p =
      p.ofLp (prependOldestRound hN 1 I) - p.ofLp (prependOldestRound hN 2 I) := by rfl

private theorem two_pow_two_mul_pred_eq {N : ℕ} (hN : 1 ≤ N) :
    2 ^ (2 * N) = 4 * 2 ^ (2 * (N - 1)) := by
  rw [show 2 * N = 2 * (N - 1) + 2 by omega, pow_add]; ring

/-- Special case 1 of Proposition 5.5 (`main.tex:1739`): `I = 0` gives
$p_{CDCC\ldots CC} - p_{DCCC\ldots CC}$. -/
theorem invDiff_zero_eq (N : ℕ) (hN : 1 ≤ N) (p : StrategySpace N) :
    invDiff N hN ⟨0, by positivity⟩ p =
      p.ofLp ⟨2 ^ (2 * (N - 1)), Nat.pow_lt_pow_right (by decide) (by omega)⟩ -
        p.ofLp ⟨2 * 2 ^ (2 * (N - 1)), by
          have := two_pow_two_mul_pred_eq hN; have : 0 < 2 ^ (2 * (N - 1)) := by positivity
          omega⟩ :=
  congrArg₂ (· - ·) (congrArg p.ofLp (Fin.ext (by simp [val_prependOldestRound])))
    (congrArg p.ofLp (Fin.ext (by simp [val_prependOldestRound])))

/-- Special case 2 of Proposition 5.5 (`main.tex:1740`): `I = lastState (N - 1)` gives
$p_{CDDD\ldots DD} - p_{DCDD\ldots DD}$. -/
theorem invDiff_lastState_eq (N : ℕ) (hN : 1 ≤ N) (p : StrategySpace N) :
    invDiff N hN (lastState (N - 1)) p =
      p.ofLp ⟨2 * 2 ^ (2 * (N - 1)) - 1, by
          have := two_pow_two_mul_pred_eq hN; have : 0 < 2 ^ (2 * (N - 1)) := by positivity
          omega⟩ -
        p.ofLp ⟨3 * 2 ^ (2 * (N - 1)) - 1, by
          have := two_pow_two_mul_pred_eq hN; have : 0 < 2 ^ (2 * (N - 1)) := by positivity
          omega⟩ := by
  have : 0 < 2 ^ (2 * (N - 1)) := by positivity
  exact congrArg₂ (· - ·) (congrArg p.ofLp (Fin.ext (by simp [val_prependOldestRound]; omega)))
    (congrArg p.ofLp (Fin.ext (by simp [val_prependOldestRound]; omega)))

private theorem dualState_div_mod_four_lt {N : ℕ} (hN : 1 ≤ N) (j : Fin (2 ^ (2 * N))) :
    (dualState N j).val / 4 =
        (dualState (N - 1) ⟨j.val / 4, by
          have hj := lt_of_lt_of_eq j.isLt (two_pow_two_mul_pred_eq hN); omega⟩).val ∧
      (dualState N j).val % 4 = (swapCDDC ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩).val := by
  suffices h : ∀ (n : ℕ) (k : Fin (2 ^ (2 * (n + 1)))),
      (dualState (n + 1) k).val / 4 =
        (dualState n ⟨k.val / 4, by
          have hk := lt_of_lt_of_eq k.isLt (two_pow_two_mul_succ_nat n); omega⟩).val ∧
      (dualState (n + 1) k).val % 4 =
        (swapCDDC ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩).val by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩; exact h m j
  intro n k; induction n with
  | zero =>
    have hm : (dualState 1 k).val = (swapCDDC ⟨k.val, k.isLt⟩).val := by
      rw [dualState_one_apply]; fin_cases k <;> simp
    have hlt : (swapCDDC ⟨k.val, k.isLt⟩).val < 4 := (swapCDDC _).isLt
    exact ⟨by rw [hm, dualState_zero, Equiv.refl_apply, Fin.val_mk, Nat.div_eq_of_lt hlt]; omega,
      by rw [hm, Nat.mod_eq_of_lt hlt]; congr 2; ext; exact (Nat.mod_eq_of_lt k.isLt).symm⟩
  | succ m ih =>
    set M := 2 ^ (2 * m); have hP : 2 ^ (2 * (m + 1)) = 4 * M := two_pow_two_mul_succ_nat m
    let d := oldestRoundIdx (by omega : 1 ≤ m + 2) k; let r := dropOldestRound (m + 2) k
    obtain ⟨ih_div, ih_mod⟩ := ih r
    have hdm : ∀ a b : ℕ, (a * (4 * M) + b) / 4 = a * M + b / 4 ∧
        (a * (4 * M) + b) % 4 = b % 4 := fun a b ↦ by
      rw [show a * (4 * M) + b = b + (a * M) * 4 by ring,
        Nat.add_mul_div_right _ _ (by decide : 0 < 4), Nat.add_mul_mod_self_right, add_comm]
      exact ⟨rfl, rfl⟩
    have hj_eq : k.val = d.val * (4 * M) + r.val := by
      have h := congrArg Fin.val (prependOldestRound_oldest_drop (by omega : 1 ≤ m + 2) k)
      have hp : 2 ^ (2 * (m + 2 - 1)) = 4 * M := by rw [show m + 2 - 1 = m + 1 by omega, hP]
      rw [val_prependOldestRound] at h
      exact h.symm.trans (congrArg (· + r.val) (congrArg (d.val * ·) hp))
    have hdual_eq : (dualState (m + 2) k).val =
        (swapCDDC d).val * (4 * M) + (dualState (m + 1) r).val := by
      conv_lhs => rw [← prependOldestRound_oldest_drop (by omega : 1 ≤ m + 2) k,
        dualState_prependOldestRound, val_prependOldestRound]
      exact congrArg (· + _) (congrArg ((swapCDDC d).val * ·) hP)
    obtain ⟨ld, lm⟩ := hdm (swapCDDC d).val (dualState (m + 1) r).val
    obtain ⟨jd, jm⟩ := hdm d.val r.val
    rw [← hdual_eq] at ld lm; rw [← hj_eq] at jd jm
    have hr4 : r.val / 4 < M := by
      have := lt_of_lt_of_eq r.isLt (by rw [show m + 2 - 1 = m + 1 by omega, hP]); omega
    have hj4 : k.val / 4 < 2 ^ (2 * (m + 1)) := by
      have := lt_of_lt_of_eq k.isLt (by rw [two_pow_two_mul_succ_nat, hP]); rw [hP]; omega
    have hq : (⟨k.val / 4, hj4⟩ : Fin (2 ^ (2 * (m + 1)))) =
        prependOldestRound (Nat.succ_pos m) d ⟨r.val / 4, hr4⟩ :=
      Fin.ext (by dsimp only; rw [val_prependOldestRound]; exact jd)
    refine ⟨?_, by rw [lm, ih_mod]; congr 2; ext; exact jm.symm⟩
    rw [ld, ih_div, hq, dualState_prependOldestRound, val_prependOldestRound]; rfl

private def dQuadrupleProb (z : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => z | ⟨1, _⟩ => 1 - z | ⟨2, _⟩ => -z | ⟨3, _⟩ => -(1 - z)

private theorem quadrupleProb_add_left (y t z : ℝ) (d : Fin 4) :
    quadrupleProb (y + t) z d = quadrupleProb y z d + t * dQuadrupleProb z d := by
  fin_cases d <;> simp [dQuadrupleProb] <;> ring

private theorem detMap_differentiableAt {n : ℕ} (M0 : Fin n → Fin n → ℝ) :
    DifferentiableAt ℝ (fun A : Fin n → Fin n → ℝ ↦ (Matrix.of A).det) M0 := by
  have hentry : ∀ i j : Fin n, ContDiff ℝ 1 (fun A : Fin n → Fin n → ℝ ↦ A i j) := fun i j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℝ) i)).contDiff
  exact (by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ hentry (σ i) i) :
    ContDiff ℝ 1 (fun A : Fin n → Fin n → ℝ ↦ (Matrix.of A).det)).differentiable one_ne_zero M0

private theorem detMap_ray_deriv_eq_zero {n : ℕ} (M0 K : Fin n → Fin n → ℝ)
    (hK : ∀ t : ℝ, (Matrix.of (M0 + t • K)).det = 0) :
    (fderiv ℝ (fun A : Fin n → Fin n → ℝ ↦ (Matrix.of A).det) M0) K = 0 := by
  have h1 := (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) K).const_add M0; rw [one_smul] at h1
  have hray := (detMap_differentiableAt M0).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  exact (by simpa [Function.comp_def] using hray : HasDerivAt
      (fun t : ℝ ↦ (Matrix.of (M0 + t • K)).det)
      ((fderiv ℝ (fun A : Fin n → Fin n → ℝ ↦ (Matrix.of A).det) M0) K) 0).unique
    ((hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq (Filter.Eventually.of_forall hK))

/-- Differentiability of `x ↦ pressDysonDet N v x q` at any strategy `p`. -/
theorem differentiableAt_pressDysonDet_left (N : ℕ) (v p q : StrategySpace N) :
    DifferentiableAt ℝ (fun x : StrategySpace N ↦ pressDysonDet N v x q) p := by
  have hcomp : (fun x : StrategySpace N ↦ pressDysonDet N v x q) =
      (fun z : StrategySpace N × StrategySpace N ↦ pressDysonDet N v z.1 z.2) ∘
        fun x : StrategySpace N ↦ (x, q) := rfl
  rw [hcomp]
  exact ((contDiff_pressDysonDet N v).differentiable (by simp) (p, q)).comp p
    (differentiableAt_id.prodMk (differentiableAt_const q))

/-- **Proposition 5.5 (gradient orthogonality to the desingularized field,
`main.tex:1732-2043`)**: for all $N \ge 1$, all
payoff vectors $\mathbf{f} \in \mathbb{R}^{2^{2N}}$, all same-decision suffixes $I$, and every
$\mathbf{p} \in \mathbb{R}^{2^{2N}}$, $\langle \nabla (p_{CD\, I} - p_{DC\, I}),
\mathrm{desingAntisymmField}_N(\mathbf{f}, \mathbf{p}) \rangle = 0$. -/
theorem inner_gradient_invDiff_desingAntisymmField {N : ℕ} (hN : 1 ≤ N)
    (f : StrategySpace N) {I : Fin (2 ^ (2 * (N - 1)))} (hI : IsSameDecisionHistory (N - 1) I)
    (p : StrategySpace N) :
    inner ℝ (gradient (invDiff N hN I) p) (desingAntisymmField N f p) = 0 := by
  let iCD := prependOldestRound hN 1 I; let iDC := prependOldestRound hN 2 I
  let g : StrategySpace N := EuclideanSpace.single iCD (1 : ℝ) - EuclideanSpace.single iDC 1
  have hinv_eq : invDiff N hN I = fun x : StrategySpace N ↦ inner ℝ g x := by
    ext x; rw [invDiff_def, inner_sub_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]; simp [iCD, iDC]
  rw [show gradient (invDiff N hN I) p = g from by
      rw [hinv_eq]; exact (hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ g).hasFDerivAt).gradient,
    real_inner_comm]
  let φ : StrategySpace N := f - matVec (playerSwapMatrix N) f
  have hφ : matVec (playerSwapMatrix N) φ = -φ := by
    ext i; simp only [φ, PiLp.sub_apply, PiLp.neg_apply, matVec_apply,
      playerSwapMatrix_mulVec_apply, dualState_involutive]; ring
  have hline : HasDerivAt (fun t : ℝ ↦ pressDysonDet N φ (p + t • g) p)
      (inner ℝ (desingAntisymmField N f p) g) 0 := by
    rw [desingAntisymmField_def]
    have hfg := hasGradientAt_iff_hasFDerivAt.mp
      (differentiableAt_pressDysonDet_left N φ p p).hasGradientAt
    have hcurv := (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) g).const_add p
    rw [one_smul] at hcurv
    simpa [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hfg.comp_hasDerivAt_of_eq (0 : ℝ) hcurv (by simp)
  have hI_fixed : dualState (N - 1) I = I :=
    (dualState_eq_self_iff_isSameDecisionHistory (N - 1) I).mpr hI
  have hdual_CD : dualState N iCD = iDC := by
    dsimp [iCD, iDC]; rw [dualState_prependOldestRound, swapCDDC_one, hI_fixed]
  have hdual_DC : dualState N iDC = iCD := by rw [← hdual_CD, dualState_involutive]
  have hi_ne : iCD ≠ iDC := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [iCD, iDC, val_prependOldestRound] at hv
    have : 0 < 2 ^ (2 * (N - 1)) := by positivity
    omega
  have hi_mod : iCD.val % 2 ^ (2 * (N - 1)) = I.val ∧ iDC.val % 2 ^ (2 * (N - 1)) = I.val := by
    simp only [iCD, iDC, val_prependOldestRound, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt I.isLt, and_self]
  let n := 2 ^ (2 * N)
  let r1 : Fin n → ℝ := fun j ↦ if j = lastState N then 0 else if j.val / 4 = I.val then
    dQuadrupleProb (p.ofLp iDC) ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ else 0
  let r2 : Fin n → ℝ := fun j ↦ if j = lastState N then 0 else if j.val / 4 = I.val then
    dQuadrupleProb (p.ofLp iCD) ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ else 0
  let M0 : Fin n → Fin n → ℝ := pressDysonMatrix N p p φ
  let E1 : Fin n → Fin n → ℝ := fun i j ↦ if i = iCD ∨ i = iDC then (r1 j - r2 j) / 2 else 0
  let E2 : Fin n → Fin n → ℝ := fun i j ↦
    if i = iCD then (r1 j + r2 j) / 2 else if i = iDC then -(r1 j + r2 j) / 2 else 0
  have hr1_last : r1 (lastState N) = 0 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hr2_last : r2 (lastState N) = 0 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hdet_eq : ∀ t : ℝ, pressDysonDet N φ (p + t • g) p =
      (Matrix.of (M0 + t • (E1 + E2))).det := fun t ↦ by
    rw [pressDysonDet_def]; congr 1; ext i j
    change pressDysonMatrix N (p + t • g) p φ i j = M0 i j + t * (E1 i j + E2 i j)
    by_cases hj : j = lastState N
    · subst hj; dsimp [E1, E2]
      split_ifs <;> simp [M0, pressDysonMatrix_apply, hr1_last, hr2_last]
    · simp only [M0, pressDysonMatrix_apply, hj, ↓reduceIte, Matrix.sub_apply,
        transitionMatrix_apply]
      by_cases hi1 : i = iCD
      · subst hi1; simp only [E1, E2, ↓reduceIte, true_or, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, show g.ofLp iCD = 1 by simp [g, hi_ne], mul_one, hi_mod.1, hdual_CD,
          r1, r2, hj]; split_ifs <;> simp [quadrupleProb_add_left]; ring
      · by_cases hi2 : i = iDC
        · subst hi2; simp only [E1, E2, hi1, ↓reduceIte, or_true, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, show g.ofLp iDC = -1 by simp [g, hi_ne.symm], mul_neg, mul_one,
            ← sub_eq_add_neg, hi_mod.2, hdual_DC, r1, r2, hj]; split_ifs
          · rw [show p.ofLp iDC - t = p.ofLp iDC + -t from sub_eq_add_neg _ _,
              quadrupleProb_add_left]; ring
          · ring
        · simp [E1, E2, g, hi1, hi2]
  let Wneg := LinearMap.ker (Matrix.toLin' (playerSwapMatrix N) + LinearMap.id)
  let UIdx := {j : Fin n // j < dualState N j ∨ j = lastState N}
  let uVec : UIdx → (Fin n → ℝ) := fun j ↦ if j.1 < dualState N j.1 then
    Pi.single j.1 (1 : ℝ) - Pi.single (dualState N j.1) 1 else Pi.single (lastState N) 1
  let U := Submodule.span ℝ (Set.range uVec)
  have hu_li : LinearIndependent ℝ uVec := by
    rw [Fintype.linearIndependent_iff]; intro c hc j₀
    have hc0 := congr_fun hc j₀.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc0
    rw [Finset.sum_eq_single j₀] at hc0
    · dsimp [uVec] at hc0; split_ifs at hc0 with hlt <;>
        [simpa [Pi.single_apply, hlt.ne] using hc0; simpa [j₀.2.resolve_left hlt] using hc0]
    · intro j _ hjne; dsimp [uVec]; have h1 : j₀.1 ≠ j.1 := fun h ↦ hjne (Subtype.ext h.symm)
      have h2 : j.1 < dualState N j.1 → j₀.1 ≠ dualState N j.1 := fun hjlt heq ↦ by
        rcases j₀.2 with hj0lt | hj0last
        · rw [heq, dualState_involutive] at hj0lt; exact lt_asymm hj0lt hjlt
        · have h := congrArg (dualState N) heq.symm
          rw [dualState_involutive, hj0last, dualState_lastState] at h
          rw [h, dualState_lastState] at hjlt; exact lt_irrefl _ hjlt
      split_ifs with hjlt
      · simp [h1, h2 hjlt]
      · simp [show j₀.1 ≠ lastState N from fun heq ↦
          hjne (Subtype.ext ((j.2.resolve_left hjlt).trans heq.symm))]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hrank_lt : Module.finrank ℝ Wneg < Module.finrank ℝ U := by
    let S_lt := Finset.univ.filter fun j : Fin n ↦ j < dualState N j
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ j < dualState N j ∨ j = lastState N) =
        S_lt ∪ {lastState N} := by ext j; simp [S_lt, or_comm]
    have hdisj : Disjoint S_lt {lastState N} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_filter]; intro h
      exact (by simpa [dualState_lastState] using h.2 : lastState N < lastState N).false
    rw [(finrank_playerSwap_toLin'_neg_and_pos hN).1, finrank_span_eq_card hu_li,
      Fintype.card_subtype, hfilt, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
      card_dualState_lt hN]; omega
  have hobs := observation5_9_orbits_and_eigenvectors hN p hφ
  have hM0_Wneg : ∀ j : UIdx, (Matrix.of M0) *ᵥ uVec j ∈ Wneg := fun j ↦ by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, Matrix.toLin'_apply]
    dsimp [uVec]; split_ifs
    · have hm : (Matrix.of M0) *ᵥ (Pi.single j.1 (1 : ℝ) - Pi.single (dualState N j.1) 1) =
          fun i ↦ M0 i j.1 - M0 i (dualState N j.1) := by
        ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_sub, mul_ite, mul_one,
          mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      rw [hm]; simpa [M0, add_eq_zero_iff_eq_neg] using hobs.2.2.1 j.1
    · have hm : (Matrix.of M0) *ᵥ Pi.single (lastState N) (1 : ℝ) =
          fun i ↦ M0 i (lastState N) := by
        ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ]
      rw [hm]; simpa [M0, add_eq_zero_iff_eq_neg] using hobs.2.2.2
  have hr_symm : ∀ j : Fin n, r1 (dualState N j) - r2 (dualState N j) = r1 j - r2 j := fun j ↦ by
    have hdm := dualState_div_mod_four_lt hN j
    have hj_last : (dualState N j = lastState N) ↔ (j = lastState N) :=
      ⟨fun h ↦ (dualState N).injective (by simpa using h), fun h ↦ by subst h; simp⟩
    have hj4 : j.val / 4 < 2 ^ (2 * (N - 1)) := by
      have hj := lt_of_lt_of_eq j.isLt (two_pow_two_mul_pred_eq hN); omega
    have hdiv_iff : ((dualState N j).val / 4 = I.val) ↔ (j.val / 4 = I.val) := by
      rw [hdm.1, ← Fin.ext_iff]; simpa [Fin.ext_iff] using
        (show (dualState (N - 1) ⟨j.val / 4, hj4⟩ = I) ↔ (⟨j.val / 4, hj4⟩ = I) from
          ⟨fun h ↦ (dualState (N - 1)).injective (by rw [h, hI_fixed]),
           fun h ↦ by rw [h, hI_fixed]⟩)
    dsimp [r1, r2]; simp only [hj_last, hdiv_iff, show
      (⟨(dualState N j).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
        swapCDDC ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ from Fin.ext hdm.2]
    split_ifs with h1 h2
    · rfl
    · rcases hd : (⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) with ⟨d, _⟩
      interval_cases d <;> simp [dQuadrupleProb] <;> ring
    · rfl
  have hE1_zero : ∀ j : UIdx, (Matrix.of E1) *ᵥ uVec j = 0 := fun j ↦ by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    dsimp only [uVec]; split_ifs
    · simp only [Pi.sub_apply, Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp [E1]; split_ifs <;> linarith [hr_symm j.1]
    · simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]; dsimp [E1]; split_ifs <;> simp [hr1_last, hr2_last]
  have hE2_Wneg : ∀ x : Fin n → ℝ, (Matrix.of E2) *ᵥ x ∈ Wneg := fun x ↦ by
    have heq : (Matrix.of E2) *ᵥ x =
        ((∑ j, (r1 j + r2 j) / 2 * x j) • (Pi.single iCD (1 : ℝ) - Pi.single iDC 1)) := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, E2, Pi.smul_apply,
        smul_eq_mul, Pi.sub_apply, Pi.single_apply]
      by_cases hi1 : i = iCD
      · subst hi1; simp [hi_ne]
      · by_cases hi2 : i = iDC
        · subst hi2; simp only [hi1, ↓reduceIte, zero_sub, mul_neg, mul_one,
            ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        · simp [hi1, hi2]
    rw [heq]; refine Submodule.smul_mem _ _ ?_; rw [mem_ker_toLin'_add_id_iff]; intro i
    have hCD : (dualState N i = iCD) ↔ (i = iDC) :=
      ⟨fun h ↦ (dualState N).injective (h.trans hdual_DC.symm), fun h ↦ by rw [h, hdual_DC]⟩
    have hDC : (dualState N i = iDC) ↔ (i = iCD) :=
      ⟨fun h ↦ (dualState N).injective (h.trans hdual_CD.symm), fun h ↦ by rw [h, hdual_CD]⟩
    simp only [Pi.sub_apply, Pi.single_apply, hCD, hDC]; ring
  have hdet_zero : ∀ B : Fin n → Fin n → ℝ,
      (∀ j : UIdx, (Matrix.of B) *ᵥ uVec j ∈ Wneg) → (Matrix.of B).det = 0 := fun B hB ↦ by
    have hU : ∀ x ∈ U, (Matrix.of B) *ᵥ x ∈ Wneg := fun x hx ↦ Submodule.span_induction
      (fun y ⟨j, hj⟩ ↦ hj ▸ hB j) (by simp)
      (fun y z _ _ hy hz ↦ by rw [Matrix.mulVec_add]; exact Wneg.add_mem hy hz)
      (fun a y _ hy ↦ by rw [Matrix.mulVec_smul]; exact Wneg.smul_mem a hy) hx
    have hni : ¬ Function.Injective (LinearMap.codRestrict Wneg
        ((Matrix.toLin' (Matrix.of B)).comp U.subtype) fun x ↦ hU x.1 x.2) := fun hi ↦
      (LinearMap.finrank_le_finrank_of_injective hi).not_gt hrank_lt
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hni; push Not at hni
    obtain ⟨⟨x, _⟩, hxker, hx0⟩ := hni
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, fun h ↦ hx0 (Subtype.ext h),
      congrArg Subtype.val ((LinearMap.mem_ker).mp hxker)⟩
  have hfE : (fderiv ℝ (fun A : Fin n → Fin n → ℝ ↦ (Matrix.of A).det) M0) (E1 + E2) = 0 := by
    rw [map_add, detMap_ray_deriv_eq_zero M0 E1 fun t ↦ hdet_zero _ fun j ↦ by
        change (Matrix.of M0 + t • Matrix.of E1) *ᵥ uVec j ∈ Wneg
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, hE1_zero j, smul_zero, add_zero]
        exact hM0_Wneg j,
      detMap_ray_deriv_eq_zero M0 E2 fun t ↦ hdet_zero _ fun j ↦ by
        change (Matrix.of M0 + t • Matrix.of E2) *ᵥ uVec j ∈ Wneg
        rw [Matrix.add_mulVec, Matrix.smul_mulVec]
        exact Wneg.add_mem (hM0_Wneg j) (Wneg.smul_mem t (hE2_Wneg (uVec j))), add_zero]
  refine hline.unique (by
    simp_rw [hdet_eq]
    have h1 := (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (E1 + E2)).const_add M0
    rw [one_smul] at h1
    simpa [hfE, Function.comp_def] using
      (detMap_differentiableAt M0).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp))

end Papers.arxiv_2411_09535
