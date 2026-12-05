module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid R. Asadi, Eric Culf, Alex May, "Rank
   lower bounds on non-local quantum computation", arXiv:2402.18647,
   https://arxiv.org/abs/2402.18647. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18647.FBB84
public import Papers.arxiv_2402_18647.CDS
import Papers.arxiv_2402_18647.FRoutingTeleportation

/-!
# Section 4: Concrete Functions, Matrix Rank Bounds, and Non-Vacuity Witnesses

Formalizes Section 4 of `arXiv:2402.18647`: linear entanglement and CDS randomness lower bounds for
Equality (`EQ`), Non-Equality (`NEQ`), Greater-Than (`GT`), Less-Than (`LT`), Set-Disjointness
(`DISJ`, including Footnote 3), and Set-Intersection (`INT`), together with the Appendix A `Ω(1)`
lower bounds from `table:FRbounds`, public disproof theorems for the rank of `¬GT` and `¬LT`
(`2^n - 1` rather than `2^n`), the mod-4 + Appendix A rescue proving `FR_1(GT) ≥ n/4` and
`FR_1(LT) ≥ n/4` for every `n : ℕ`, and explicit `n = 2` joint-hypothesis non-vacuity witnesses.

## Main definitions

* `Papers.arxiv_2402_18647.bitVecToNat`, `bitVecEquivFin`: binary encoding
  `(Fin n → Bool) ≃ Fin (2^n)`.
* `Papers.arxiv_2402_18647.eqFn`, `neqFn`, `gtFn`, `ltFn`, `disjFn`, `intFn`: the six Boolean
  functions of Section 4.

## Main results

* `Papers.arxiv_2402_18647.minZeroPatternRank_eqFn`, `minZeroPatternRank_gtFn`,
  `minZeroPatternRank_ltFn`, `minZeroPatternRank_disjFn`, `minZeroPatternRank_not_intFn`: exact
  full-rank theorems (`= 2^n`).
* `Papers.arxiv_2402_18647.not_gtFn_rank_ne_two_pow`, `minZeroPatternRank_not_gtFn`,
  `not_ltFn_rank_ne_two_pow`, `minZeroPatternRank_not_ltFn`: public disproofs showing that every
  matrix matching `¬GT` or `¬LT` has rank at most `2^n - 1` (exact minimum rank `2^n - 1` for
  `n ≥ 1`), refuting the full-rank remark in `main.tex` L936–940.
* `Papers.arxiv_2402_18647.fRoutingCostZero_eqFn_ge`, `fBB84CostPerfect_eqFn_ge`,
  `fRoutingCostOne_neqFn_ge`, `fRoutingCostZero_gtFn_ge`, `fBB84CostPerfect_gtFn_ge`,
  `fRoutingCostOne_gtFn_ge`, `fRoutingCostZero_ltFn_ge`, `fBB84CostPerfect_ltFn_ge`,
  `fRoutingCostOne_ltFn_ge`, `fRoutingCostZero_disjFn_ge`, `fBB84CostPerfect_disjFn_ge`,
  `fRoutingCostOne_intFn_ge`, plus corresponding `ppCDSRandomness`/`pcCDSRandomness` and Appendix A
  `Ω(1)` bounds.
-/

public section

namespace Papers.arxiv_2402_18647

open Matrix Finset
open scoped BigOperators

/-! ### Binary encoding `(Fin n → Bool) ≃ Fin (2 ^ n)` -/

section BitVecEncoding

/-- Binary integer value `∑ i, (if x i then 2^i else 0)` of an `n`-bit string `x : Fin n → Bool`. -/
def bitVecToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0

theorem bitVecToNat_zero (x : Fin 0 → Bool) : bitVecToNat x = 0 := by
  simp [bitVecToNat]

theorem bitVecToNat_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    bitVecToNat x = (if x 0 then 1 else 0) + 2 * bitVecToNat (fun i : Fin n => x i.succ) := by
  unfold bitVecToNat
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x i.succ <;> simp [h]

theorem bitVecToNat_lt {n : ℕ} (x : Fin n → Bool) : bitVecToNat x < 2 ^ n := by
  induction n with
  | zero => simp [bitVecToNat]
  | succ k ih =>
    rw [bitVecToNat_succ, pow_succ']
    have htail := ih (fun i : Fin k => x i.succ)
    cases h0 : x 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem bitVecToNat_injective (n : ℕ) : Function.Injective (@bitVecToNat n) := by
  induction n with
  | zero => intro x y _; funext i; exact Fin.elim0 i
  | succ k ih =>
    intro x y hxy
    rw [bitVecToNat_succ, bitVecToNat_succ] at hxy
    have h0 : x 0 = y 0 := by
      cases hx : x 0 <;> cases hy : y 0 <;>
        simp only [hx, hy, ↓reduceIte, Bool.false_eq_true] at hxy <;> try rfl
      · omega
      · omega
    have htail_eq : bitVecToNat (fun i : Fin k => x i.succ) =
        bitVecToNat (fun i : Fin k => y i.succ) := by
      rw [h0] at hxy; omega
    have htail := ih htail_eq
    funext i
    refine Fin.cases h0 (fun j => congrFun htail j) i

/-- Canonical bijection `(Fin n → Bool) ≃ Fin (2 ^ n)` induced by `bitVecToNat`. -/
noncomputable def bitVecEquivFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Equiv.ofBijective (fun x => ⟨bitVecToNat x, bitVecToNat_lt x⟩) <| by
    have hinj : Function.Injective (fun x : Fin n → Bool =>
        (⟨bitVecToNat x, bitVecToNat_lt x⟩ : Fin (2 ^ n))) := fun x y h =>
      bitVecToNat_injective n (congrArg Fin.val h)
    have hcard : Fintype.card (Fin n → Bool) = Fintype.card (Fin (2 ^ n)) := by
      simp [Fintype.card_bool, Fintype.card_fin]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

theorem bitVecEquivFin_apply {n : ℕ} (x : Fin n → Bool) :
    (bitVecEquivFin n x : ℕ) = bitVecToNat x := by
  rfl

theorem bitVecToNat_symm {n : ℕ} (k : Fin (2 ^ n)) :
    bitVecToNat ((bitVecEquivFin n).symm k) = k.1 := by
  have h := (bitVecEquivFin n).apply_symm_apply k
  exact congrArg Fin.val h

theorem bitVecToNat_all_false (n : ℕ) : bitVecToNat (fun _ : Fin n => false) = 0 := by
  simp [bitVecToNat]

theorem bitVecToNat_all_true (n : ℕ) : bitVecToNat (fun _ : Fin n => true) = 2 ^ n - 1 := by
  induction n with
  | zero => simp [bitVecToNat]
  | succ k ih =>
    rw [bitVecToNat_succ]
    simp only [↓reduceIte, ih, pow_succ']
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    omega

theorem bitVecToNat_le_of_imp {n : ℕ} {x y : Fin n → Bool}
    (h : ∀ i : Fin n, x i = true → y i = true) :
    bitVecToNat x ≤ bitVecToNat y := by
  unfold bitVecToNat
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hx : x i = true
  · simp only [hx, h i hx, ↓reduceIte, le_refl]
  · simp only [hx]
    exact Nat.zero_le _

end BitVecEncoding

/-! ### Elementary Matrix Rank Lemmas -/

section MatrixRankHelpers

/-- Extracting any `k × k` submatrix (via arbitrary row/column maps `r, c`) never increases rank. -/
theorem rank_submatrix_le_rank {X Y : Type*} [Finite X] [Fintype Y]
    {k : ℕ} (g : Matrix X Y ℝ) (r : Fin k → X) (c : Fin k → Y) :
    (Matrix.of fun i j : Fin k => g (r i) (c j)).rank ≤ g.rank := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let Pr : Matrix (Fin k) X ℝ := Matrix.of fun i x => if x = r i then 1 else 0
  let Pc : Matrix Y (Fin k) ℝ := Matrix.of fun y j => if y = c j then 1 else 0
  have hfac : (Matrix.of fun i j : Fin k => g (r i) (c j)) = Pr * g * Pc := by
    ext i j
    simp only [of_apply, Matrix.mul_apply, Pr, Pc]
    rw [Finset.sum_eq_single (c j)]
    · rw [Finset.sum_eq_single (r i)]
      · simp
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro y _ hy; simp [hy]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hfac]
  exact le_trans (Matrix.rank_mul_le_left (Pr * g) Pc) (Matrix.rank_mul_le_right Pr g)

/-- An upper-triangular `m × m` real matrix with nonzero diagonal entries has full rank `m`. -/
theorem rank_eq_of_upperTriangular {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hup : ∀ i j : Fin m, j < i → M i j = 0) (hdiag : ∀ i : Fin m, M i i ≠ 0) :
    M.rank = m := by
  have hker : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    -- Downward strong induction on `k = m - 1 - i`.
    have hdown : ∀ k : ℕ, (hk : k < m) → v ⟨m - 1 - k, by omega⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        let i : Fin m := ⟨m - 1 - k, by omega⟩
        have hrow := congrFun hv i
        rw [Matrix.mulVec, dotProduct] at hrow
        have hsingle : ∑ j : Fin m, M i j * v j = M i i * v i := by
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · rw [hup i j hlt, zero_mul]
            · have hk' : m - 1 - j.1 < k := by
                change m - 1 - k < j.1 at hgt; omega
              have hj0 : v j = 0 := by
                have h := ih (m - 1 - j.1) hk' (by omega)
                have hjeq : (⟨m - 1 - (m - 1 - j.1), by omega⟩ : Fin m) = j := by
                  ext; dsimp; omega
                rwa [hjeq] at h
              rw [hj0, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hsingle] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hdiag i)
    funext i
    have h := hdown (m - 1 - i.1) (by omega)
    have hieq : (⟨m - 1 - (m - 1 - i.1), by omega⟩ : Fin m) = i := by ext; dsimp; omega
    rwa [hieq] at h
  have hrt := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrt
  exact hrt

/-- A lower-triangular `m × m` real matrix with nonzero diagonal entries has full rank `m`. -/
theorem rank_eq_of_lowerTriangular {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hlo : ∀ i j : Fin m, i < j → M i j = 0) (hdiag : ∀ i : Fin m, M i i ≠ 0) :
    M.rank = m := by
  let rev : Fin m → Fin m := fun i => ⟨m - 1 - i.1, by omega⟩
  have hM' := rank_eq_of_upperTriangular (Matrix.of fun i j => M (rev i) (rev j))
    (fun i j hji => hlo (rev i) (rev j) (by simp only [Fin.lt_def, rev]; omega))
    (fun i => hdiag (rev i))
  have hle1 : m ≤ M.rank := hM'.symm.le.trans (rank_submatrix_le_rank M rev rev)
  have hle2 : M.rank ≤ m := by
    simpa [Fintype.card_fin] using Matrix.rank_le_card_height M
  exact le_antisymm hle2 hle1

/-- If a matrix `g` has an identically zero row `x₀`, then `g.rank ≤ |X| - 1`. -/
theorem rank_le_card_sub_one_of_zero_row {X Y : Type*} [Fintype X] [Fintype Y]
    (g : Matrix X Y ℝ) (x₀ : X) (hrow : ∀ y : Y, g x₀ y = 0) :
    g.rank ≤ Fintype.card X - 1 := by
  classical
  let P : Matrix X { x : X // x ≠ x₀ } ℝ := Matrix.of fun x x' => if x = x'.1 then 1 else 0
  let gred : Matrix { x : X // x ≠ x₀ } Y ℝ := Matrix.of fun x' y => g x'.1 y
  have hfac : g = P * gred := by
    ext x y
    simp only [Matrix.mul_apply, P, gred, of_apply]
    by_cases hx : x = x₀
    · subst hx
      rw [hrow y]
      symm
      refine Finset.sum_eq_zero fun x' _ => ?_
      simp [Ne.symm x'.2]
    · rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp
      · intro x' _ hx'
        have hne : x ≠ x'.1 := fun h => hx' (Subtype.ext h.symm)
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hfac]
  refine le_trans (Matrix.rank_mul_le_right P gred) ?_
  refine le_trans (Matrix.rank_le_card_height gred) ?_
  have hcard : Fintype.card { x : X // x ≠ x₀ } = Fintype.card X - 1 := by
    simp [Fintype.card_subtype_compl]
  omega

/-- Indicator matrix `1_{f(x,y) = true}` matches the zero pattern of `f`. -/
private theorem matchesZeroPattern_indicator {X Y : Type*} (f : X × Y → Bool) :
    MatchesZeroPattern (Matrix.of fun (x : X) (y : Y) => if f (x, y) then (1 : ℝ) else 0) f := by
  intro x y
  cases h : f (x, y) <;> simp [h]

/-- **Mod-4 arithmetic lemma**: for `n ≥ 2`, `2^n - 1 ≤ d^4` implies `2^n ≤ d^4` (since
`d^4 % 4 ∈ {0, 1}` whereas `(2^n - 1) % 4 = 3`). -/
theorem two_pow_le_pow_four_of_sub_one_le {n d : ℕ} (hn : 2 ≤ n) (hle : 2 ^ n - 1 ≤ d ^ 4) :
    2 ^ n ≤ d ^ 4 := by
  have h4div : 4 ∣ 2 ^ n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add]
    exact dvd_mul_right 4 (2 ^ k)
  have hne : d ^ 4 ≠ 2 ^ n - 1 := by
    intro heq
    have hmod_rhs : (2 ^ n - 1) % 4 = 3 := by
      obtain ⟨m, hm⟩ := h4div
      have hmpos : 1 ≤ m := by
        have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
        omega
      rw [hm]; omega
    have hmod_lhs : d ^ 4 % 4 = 0 ∨ d ^ 4 % 4 = 1 := by
      have hd := Nat.mod_two_eq_zero_or_one d
      rcases hd with h0 | h1
      · left
        have h2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero h0
        obtain ⟨q, rfl⟩ := h2
        have : (2 * q) ^ 4 = 4 * (4 * q ^ 4) := by ring
        rw [this]; omega
      · right
        have hq : d = 2 * (d / 2) + 1 := by omega
        set q := d / 2
        rw [hq]
        have : (2 * q + 1) ^ 4 = 4 * (4 * q ^ 4 + 8 * q ^ 3 + 6 * q ^ 2 + 2 * q) + 1 := by ring
        rw [this]; omega
    rw [heq, hmod_rhs] at hmod_lhs
    omega
  omega

end MatrixRankHelpers

/-! ### Section 4 Concrete Boolean Functions -/

section ConcreteFunctionDefs

/-- Equality function `EQ_n(x, y) = 1` iff `x = y` (`main.tex` L904–909). -/
@[expose] def eqFn (n : ℕ) : (Fin n → Bool) × (Fin n → Bool) → Bool :=
  fun p => decide (p.1 = p.2)

/-- Non-Equality function `NEQ_n(x, y) = 1` iff `x ≠ y` (`main.tex` L914–917). -/
@[expose] def neqFn (n : ℕ) : (Fin n → Bool) × (Fin n → Bool) → Bool :=
  fun p => !(eqFn n p)

/-- Greater-Than function `GT_n(x, y) = 1` iff `x ≥ y` (`main.tex` L926–931). -/
@[expose] def gtFn (n : ℕ) : (Fin n → Bool) × (Fin n → Bool) → Bool :=
  fun p => decide (bitVecToNat p.2 ≤ bitVecToNat p.1)

/-- Less-Than function `LT_n(x, y) = 1` iff `x ≤ y` (`main.tex` L940). -/
@[expose] def ltFn (n : ℕ) : (Fin n → Bool) × (Fin n → Bool) → Bool :=
  fun p => decide (bitVecToNat p.1 ≤ bitVecToNat p.2)

/-- Set-Disjointness function `DISJ_n(x, y) = 1` iff `∀ i, ¬(x_i ∧ y_i)` (`main.tex` L948–952). -/
@[expose] def disjFn (n : ℕ) : (Fin n → Bool) × (Fin n → Bool) → Bool :=
  fun p => decide (∀ i : Fin n, !(p.1 i && p.2 i))

/-- Set-Intersection function `INT_n(x, y) = 1` iff `∃ i, x_i ∧ y_i` (`main.tex` L953–956). -/
@[expose] def intFn (n : ℕ) : (Fin n → Bool) × (Fin n → Bool) → Bool :=
  fun p => !(disjFn n p)

end ConcreteFunctionDefs

/-! ### Matrix Rank Theorems and Public Disproofs for `¬GT` and `¬LT` -/

section MatrixRankTheorems

/-- Every matrix matching `EQ_n` has full rank `2^n`, hence `minZeroPatternRank (eqFn n) = 2^n`. -/
theorem minZeroPatternRank_eqFn (n : ℕ) : minZeroPatternRank (eqFn n) = 2 ^ n := by
  apply le_antisymm
  · refine le_trans (minZeroPatternRank_le_of_matches (matchesZeroPattern_indicator (eqFn n))) ?_
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Matrix.rank_le_card_height (Matrix.of fun (x y : Fin n → Bool) =>
        if eqFn n (x, y) then (1 : ℝ) else 0)
  · refine le_minZeroPatternRank_iff.mpr fun g hg => ?_
    let e := bitVecEquivFin n
    have hM := rank_eq_of_upperTriangular
      (Matrix.of fun i j : Fin (2 ^ n) => g (e.symm i) (e.symm j))
      (fun i j hji => by
        rw [of_apply, hg]
        have hne : e.symm i ≠ e.symm j := fun h => (ne_of_gt hji) (e.symm.injective h)
        simp [eqFn, hne])
      (fun i => by
        rw [of_apply]
        intro h0
        have h := (hg (e.symm i) (e.symm i)).mp h0
        simp [eqFn] at h)
    rw [← hM]
    exact rank_submatrix_le_rank g e.symm e.symm

/-- `minZeroPatternRank (¬NEQ_n) = 2^n`. -/
theorem minZeroPatternRank_not_neqFn (n : ℕ) :
    minZeroPatternRank (fun p => !(neqFn n p)) = 2 ^ n := by
  have heq : (fun p => !(neqFn n p)) = eqFn n := by
    funext p; simp [neqFn]
  rw [heq]
  exact minZeroPatternRank_eqFn n

/-- Every matrix matching `GT_n` (`x ≥ y`) is lower triangular with nonzero diagonal, so
`minZeroPatternRank (gtFn n) = 2^n`. -/
theorem minZeroPatternRank_gtFn (n : ℕ) : minZeroPatternRank (gtFn n) = 2 ^ n := by
  apply le_antisymm
  · refine le_trans (minZeroPatternRank_le_of_matches (matchesZeroPattern_indicator (gtFn n))) ?_
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Matrix.rank_le_card_height (Matrix.of fun (x y : Fin n → Bool) =>
        if gtFn n (x, y) then (1 : ℝ) else 0)
  · refine le_minZeroPatternRank_iff.mpr fun g hg => ?_
    let e := bitVecEquivFin n
    have hM := rank_eq_of_lowerTriangular
      (Matrix.of fun i j : Fin (2 ^ n) => g (e.symm i) (e.symm j))
      (fun i j hij => by
        rw [of_apply, hg]
        simp only [gtFn, e, bitVecToNat_symm, decide_eq_false_iff_not, not_le]
        exact hij)
      (fun i => by
        rw [of_apply]
        intro h0
        have h := (hg (e.symm i) (e.symm i)).mp h0
        simp [gtFn] at h)
    rw [← hM]
    exact rank_submatrix_le_rank g e.symm e.symm

/-- Every matrix matching `LT_n` (`x ≤ y`) is upper triangular with nonzero diagonal, so
`minZeroPatternRank (ltFn n) = 2^n`. -/
theorem minZeroPatternRank_ltFn (n : ℕ) : minZeroPatternRank (ltFn n) = 2 ^ n := by
  apply le_antisymm
  · refine le_trans (minZeroPatternRank_le_of_matches (matchesZeroPattern_indicator (ltFn n))) ?_
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Matrix.rank_le_card_height (Matrix.of fun (x y : Fin n → Bool) =>
        if ltFn n (x, y) then (1 : ℝ) else 0)
  · refine le_minZeroPatternRank_iff.mpr fun g hg => ?_
    let e := bitVecEquivFin n
    have hM := rank_eq_of_upperTriangular
      (Matrix.of fun i j : Fin (2 ^ n) => g (e.symm i) (e.symm j))
      (fun i j hji => by
        rw [of_apply, hg]
        simp only [ltFn, e, bitVecToNat_symm, decide_eq_false_iff_not, not_le]
        exact hji)
      (fun i => by
        rw [of_apply]
        intro h0
        have h := (hg (e.symm i) (e.symm i)).mp h0
        simp [ltFn] at h)
    rw [← hM]
    exact rank_submatrix_le_rank g e.symm e.symm

/-- **Public disproof (`main.tex` L936)**: for every `n : ℕ`, every matrix `g` matching `¬GT_n`
(`g(x, y) = 0 ↔ x ≥ y`) has an all-zero last row (`x = 1...1`), so `rank g ≤ 2^n - 1` and
`rank g ≠ 2^n` (not full rank). -/
theorem not_gtFn_rank_ne_two_pow (n : ℕ)
    (g : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (hg : MatchesZeroPattern g (fun p => !(gtFn n p))) :
    g.rank ≤ 2 ^ n - 1 ∧ g.rank ≠ 2 ^ n := by
  have hrow : ∀ y : Fin n → Bool, g (fun _ => true) y = 0 := fun y => by
    rw [hg]
    simp only [gtFn, Bool.not_eq_false', decide_eq_true_eq, bitVecToNat_all_true]
    have hlt := bitVecToNat_lt y
    omega
  have hle : g.rank ≤ 2 ^ n - 1 := by
    have h := rank_le_card_sub_one_of_zero_row g (fun _ => true) hrow
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  exact ⟨hle, by omega⟩

/-- Exact minimum zero-pattern rank of `¬GT_n` for all `n : ℕ`: equals `2^n - 1`. -/
theorem minZeroPatternRank_not_gtFn (n : ℕ) :
    minZeroPatternRank (fun p => !(gtFn n p)) = 2 ^ n - 1 := by
  apply le_antisymm
  · refine le_trans
      (minZeroPatternRank_le_of_matches (matchesZeroPattern_indicator (fun p => !(gtFn n p)))) ?_
    exact (not_gtFn_rank_ne_two_pow n _ (matchesZeroPattern_indicator _)).1
  · refine le_minZeroPatternRank_iff.mpr fun g hg => ?_
    let e := bitVecEquivFin n
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    let r : Fin (2 ^ n - 1) → (Fin n → Bool) := fun i => e.symm ⟨i.1, by omega⟩
    let c : Fin (2 ^ n - 1) → (Fin n → Bool) := fun j => e.symm ⟨j.1 + 1, by omega⟩
    have hM := rank_eq_of_upperTriangular
      (Matrix.of fun i j : Fin (2 ^ n - 1) => g (r i) (c j))
      (fun i j hji => by
        rw [of_apply, hg]
        simp only [gtFn, r, c, e, bitVecToNat_symm, Bool.not_eq_false', decide_eq_true_eq]
        exact Nat.succ_le_of_lt hji)
      (fun i => by
        rw [of_apply]
        intro h0
        have h := (hg (r i) (c i)).mp h0
        simp only [gtFn, r, c, e, bitVecToNat_symm, Bool.not_eq_false', decide_eq_true_eq] at h
        omega)
    rw [← hM]
    exact rank_submatrix_le_rank g r c

/-- **Public disproof (`main.tex` L940)**: for every `n : ℕ`, every matrix `g` matching `¬LT_n`
(`g(x, y) = 0 ↔ x ≤ y`) has an all-zero first row (`x = 0...0`), so `rank g ≤ 2^n - 1` and
`rank g ≠ 2^n`. -/
theorem not_ltFn_rank_ne_two_pow (n : ℕ)
    (g : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (hg : MatchesZeroPattern g (fun p => !(ltFn n p))) :
    g.rank ≤ 2 ^ n - 1 ∧ g.rank ≠ 2 ^ n := by
  have hrow : ∀ y : Fin n → Bool, g (fun _ => false) y = 0 := fun y => by
    rw [hg]
    simp [ltFn, bitVecToNat_all_false]
  have hle : g.rank ≤ 2 ^ n - 1 := by
    have h := rank_le_card_sub_one_of_zero_row g (fun _ => false) hrow
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  exact ⟨hle, by omega⟩

/-- Exact minimum zero-pattern rank of `¬LT_n` for all `n : ℕ`: equals `2^n - 1`. -/
theorem minZeroPatternRank_not_ltFn (n : ℕ) :
    minZeroPatternRank (fun p => !(ltFn n p)) = 2 ^ n - 1 := by
  apply le_antisymm
  · refine le_trans
      (minZeroPatternRank_le_of_matches (matchesZeroPattern_indicator (fun p => !(ltFn n p)))) ?_
    exact (not_ltFn_rank_ne_two_pow n _ (matchesZeroPattern_indicator _)).1
  · refine le_minZeroPatternRank_iff.mpr fun g hg => ?_
    let e := bitVecEquivFin n
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    let r : Fin (2 ^ n - 1) → (Fin n → Bool) := fun i => e.symm ⟨i.1 + 1, by omega⟩
    let c : Fin (2 ^ n - 1) → (Fin n → Bool) := fun j => e.symm ⟨j.1, by omega⟩
    have hM := rank_eq_of_lowerTriangular
      (Matrix.of fun i j : Fin (2 ^ n - 1) => g (r i) (c j))
      (fun i j hij => by
        rw [of_apply, hg]
        simp only [ltFn, r, c, e, bitVecToNat_symm, Bool.not_eq_false', decide_eq_true_eq]
        exact Nat.succ_le_of_lt hij)
      (fun i => by
        rw [of_apply]
        intro h0
        have h := (hg (r i) (c i)).mp h0
        simp only [ltFn, r, c, e, bitVecToNat_symm, Bool.not_eq_false', decide_eq_true_eq] at h
        omega)
    rw [← hM]
    exact rank_submatrix_le_rank g r c

/-- **Footnote 3 (`main.tex` L948)**: permuting columns by bitwise complement `y ↦ !y` makes
`DISJ_n` upper triangular with nonzero diagonal, so `minZeroPatternRank (disjFn n) = 2^n`. -/
theorem minZeroPatternRank_disjFn (n : ℕ) : minZeroPatternRank (disjFn n) = 2 ^ n := by
  apply le_antisymm
  · refine le_trans (minZeroPatternRank_le_of_matches (matchesZeroPattern_indicator (disjFn n))) ?_
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Matrix.rank_le_card_height (Matrix.of fun (x y : Fin n → Bool) =>
        if disjFn n (x, y) then (1 : ℝ) else 0)
  · refine le_minZeroPatternRank_iff.mpr fun g hg => ?_
    let e := bitVecEquivFin n
    let r : Fin (2 ^ n) → (Fin n → Bool) := fun i => e.symm i
    let c : Fin (2 ^ n) → (Fin n → Bool) := fun j k => !(e.symm j k)
    have hM := rank_eq_of_upperTriangular
      (Matrix.of fun i j : Fin (2 ^ n) => g (r i) (c j))
      (fun i j hji => by
        rw [of_apply, hg]
        simp only [disjFn, r, c, decide_eq_false_iff_not, not_forall]
        by_contra hall
        push Not at hall
        have himp : ∀ k : Fin n, e.symm i k = true → e.symm j k = true := by
          intro k hk
          have h := hall k
          rw [hk] at h
          cases hj : e.symm j k <;> simp [hj] at h; rfl
        have hle := bitVecToNat_le_of_imp himp
        rw [bitVecToNat_symm, bitVecToNat_symm] at hle
        exact not_le_of_gt hji hle)
      (fun i => by
        rw [of_apply]
        intro h0
        have h := (hg (r i) (c i)).mp h0
        simp only [disjFn, r, c, decide_eq_false_iff_not, not_forall] at h
        obtain ⟨k, hk⟩ := h
        cases e.symm i k <;> simp at hk)
    rw [← hM]
    exact rank_submatrix_le_rank g r c

/-- `minZeroPatternRank (¬INT_n) = 2^n`. -/
theorem minZeroPatternRank_not_intFn (n : ℕ) :
    minZeroPatternRank (fun p => !(intFn n p)) = 2 ^ n := by
  have heq : (fun p => !(intFn n p)) = disjFn n := by
    funext p; simp [intFn]
  rw [heq]
  exact minZeroPatternRank_disjFn n

end MatrixRankTheorems

/-! ### Section 4 Lower Bounds for `f`-routing, `f`-BB84, and CDS -/

section Section4LowerBounds

private theorem quarter_logb_two_pow (n : ℕ) :
    (1 / 4 : ℝ) * Real.logb 2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) / 4 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  ring

private theorem quarter_logb_two_pow_sub_one (n : ℕ) :
    (1 / 4 : ℝ) * (Real.logb 2 ((2 ^ n : ℕ) : ℝ) - 1) = (1 / 4 : ℝ) * ((n : ℝ) - 1) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  ring

/-- **Equality (`main.tex` L912)**: `FR₀(EQ_n) ≥ n / 4`. -/
theorem fRoutingCostZero_eqFn_ge (n : ℕ) : (n : ℝ) / 4 ≤ fRoutingCostZero (eqFn n) := by
  have hr := minZeroPatternRank_eqFn n
  have h := fRoutingCostZero_ge_quarter_log_rank (eqFn n) (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow] at h
  exact h

/-- **Equality (`main.tex` L912)**: `pFBB84(EQ_n) ≥ (1/4)(n - 1)`. -/
theorem fBB84CostPerfect_eqFn_ge (n : ℕ) :
    (1 / 4 : ℝ) * ((n : ℝ) - 1) ≤ fBB84CostPerfect (eqFn n) := by
  have hr := minZeroPatternRank_eqFn n
  have h := fBB84CostPerfect_ge_quarter_log_rank (eqFn n) (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow_sub_one] at h
  exact h

/-- **Equality CDS**: `ppCDS̄(EQ_n) ≥ n / 4` for all `0 ≤ ε < 1/2`. -/
theorem ppCDSRandomness_eqFn_ge (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (n : ℝ) / 4 ≤ ppCDSRandomness (eqFn n) ε := by
  have hr := minZeroPatternRank_eqFn n
  have h := ppCDSRandomness_ge_quarter_log_rank (eqFn n) hε0 hε (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow] at h
  exact h

/-- **Non-Equality (`main.tex` L916)**: `FR₁(NEQ_n) ≥ n / 4`. -/
theorem fRoutingCostOne_neqFn_ge (n : ℕ) : (n : ℝ) / 4 ≤ fRoutingCostOne (neqFn n) := by
  have hr := minZeroPatternRank_not_neqFn n
  have h := fRoutingCostOne_ge_quarter_log_rank (neqFn n) (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow] at h
  exact h

/-- **Non-Equality `f`-BB84**: `pFBB84(NEQ_n) ≥ (1/4)(n - 1)`. -/
theorem fBB84CostPerfect_neqFn_ge (n : ℕ) :
    (1 / 4 : ℝ) * ((n : ℝ) - 1) ≤ fBB84CostPerfect (neqFn n) := by
  have hr := minZeroPatternRank_not_neqFn n
  have h := fBB84CostPerfect_ge_quarter_log_rank_neg (neqFn n) (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow_sub_one] at h
  exact h

/-- **Non-Equality CDS**: `pcCDS̄(NEQ_n) ≥ n / 4` for all `0 ≤ δ < 1/4`. -/
theorem pcCDSRandomness_neqFn_ge (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 4) :
    (n : ℝ) / 4 ≤ pcCDSRandomness (neqFn n) δ := by
  have hr := minZeroPatternRank_not_neqFn n
  have h := pcCDSRandomness_ge_quarter_log_rank (neqFn n) hδ0 hδ (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow] at h
  exact h

/-- **Greater-Than (`main.tex` L934)**: `FR₀(GT_n) ≥ n / 4`. -/
theorem fRoutingCostZero_gtFn_ge (n : ℕ) : (n : ℝ) / 4 ≤ fRoutingCostZero (gtFn n) := by
  have hr := minZeroPatternRank_gtFn n
  have h := fRoutingCostZero_ge_quarter_log_rank (gtFn n) (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow] at h
  exact h

/-- **Greater-Than (`main.tex` L934)**: `pFBB84(GT_n) ≥ (1/4)(n - 1)`. -/
theorem fBB84CostPerfect_gtFn_ge (n : ℕ) :
    (1 / 4 : ℝ) * ((n : ℝ) - 1) ≤ fBB84CostPerfect (gtFn n) := by
  have hr := minZeroPatternRank_gtFn n
  have h := fBB84CostPerfect_ge_quarter_log_rank (gtFn n) (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow_sub_one] at h
  exact h

/-- **Greater-Than CDS (`ppCDS`)**: `ppCDS̄(GT_n) ≥ n / 4` for all `0 ≤ ε < 1/2`. -/
theorem ppCDSRandomness_gtFn_ge (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (n : ℝ) / 4 ≤ ppCDSRandomness (gtFn n) ε := by
  have hr := minZeroPatternRank_gtFn n
  have h := ppCDSRandomness_ge_quarter_log_rank (gtFn n) hε0 hε (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow] at h
  exact h

/-- **Greater-Than (`main.tex` L938, full rescue for ALL `n : ℕ`)**: `FR₁(GT_n) ≥ n / 4`.
Although `minZeroPatternRank (¬GT_n) = 2^n - 1 < 2^n` (`not_gtFn_rank_ne_two_pow`), for `n ≥ 2`
we have `d_E^4 ≥ 2^n - 1 → d_E^4 ≥ 2^n` by `two_pow_le_pow_four_of_sub_one_le`, and for `n = 1`
Appendix A (`fRouting_one_sided_schmidtRank_ge_two`) gives `d_E ≥ 2`. -/
theorem fRoutingCostOne_gtFn_ge (n : ℕ) : (n : ℝ) / 4 ≤ fRoutingCostOne (gtFn n) := by
  obtain ⟨P₀, hP₀⟩ := exists_fRoutingCorrect_zero_zero (gtFn n)
  have hP₀' : IsFRoutingCorrect P₀ (gtFn n) (1 / 20) 0 :=
    ⟨fun x y hxy => let ⟨D, hD⟩ := hP₀.1 x y hxy; ⟨D, by linarith⟩, hP₀.2⟩
  refine le_csInf ⟨P₀.entanglementCost, P₀, hP₀', rfl⟩ ?_
  rintro c ⟨P, hP, rfl⟩
  rcases n with _ | _ | k
  · simp only [Nat.cast_zero, zero_div]
    exact P.entanglementCost_nonneg
  · -- `n = 1`: non-constant row `x₀ = false`, `y₀ = true`, `y₁ = false`.
    have hd2 : 2 ≤ P.resourceSchmidtRank :=
      fRouting_one_sided_schmidtRank_ge_two (Or.inr hP)
        (fun _ => false) (fun _ => true) (fun _ => false)
        (by simp [gtFn, bitVecToNat]) (by simp [gtFn, bitVecToNat])
    have hlog : (1 : ℝ) ≤ P.entanglementCost := by
      rw [NLQCProtocol.entanglementCost_eq, ← Real.logb_self_eq_one one_lt_two]
      exact Real.logb_le_logb_of_le one_lt_two two_pos (by exact_mod_cast hd2)
    norm_num; linarith
  · -- `n = k + 2 ≥ 2`: `2^n - 1 ≤ d_E^4` implies `2^n ≤ d_E^4` mod 4!
    have hε₀ : (1 / 20 : ℝ) < 1 - (Fintype.card Bool : ℝ)⁻¹ := by norm_num
    have hmatch : MatchesZeroPattern (Matrix.of (fRoutingStructureFn P.swapOutputs))
        (fun p => !(gtFn (k + 2) p)) :=
      fRoutingStructureFn_eq_zero_iff hε₀ (isFRoutingCorrect_swapOutputs hP)
    have hrank_sub : 2 ^ (k + 2) - 1 ≤ P.resourceSchmidtRank ^ 4 := by
      rw [← minZeroPatternRank_not_gtFn (k + 2), ← P.resourceSchmidtRank_swapOutputs]
      exact le_trans (minZeroPatternRank_le_of_matches hmatch)
        (rank_fRoutingStructureFn_le P.swapOutputs)
    have hrank : 2 ^ (k + 2) ≤ P.resourceSchmidtRank ^ 4 :=
      two_pow_le_pow_four_of_sub_one_le (by omega) hrank_sub
    have hlog : Real.logb 2 ((2 ^ (k + 2) : ℕ) : ℝ) ≤
        Real.logb 2 ((P.resourceSchmidtRank : ℝ) ^ 4) := by
      refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
      exact_mod_cast hrank
    rw [Real.logb_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] at hlog
    rw [NLQCProtocol.entanglementCost_eq]
    push_cast at hlog ⊢
    linarith

/-- **Greater-Than CDS (`pcCDS`)**: `pcCDS̄(GT_n) ≥ n / 4` for all `n : ℕ` and `0 ≤ δ ≤ 1/400`. -/
theorem pcCDSRandomness_gtFn_ge (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 400) :
    (n : ℝ) / 4 ≤ pcCDSRandomness (gtFn n) δ :=
  le_trans (fRoutingCostOne_gtFn_ge n) (pcCDSRandomness_ge_fRoutingCostOne (gtFn n) hδ0 hδ)

/-- **Less-Than (`main.tex` L940)**: `FR₀(LT_n) ≥ n / 4`. -/
theorem fRoutingCostZero_ltFn_ge (n : ℕ) : (n : ℝ) / 4 ≤ fRoutingCostZero (ltFn n) := by
  have hr := minZeroPatternRank_ltFn n
  have h := fRoutingCostZero_ge_quarter_log_rank (ltFn n) (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow] at h
  exact h

/-- **Less-Than (`main.tex` L940)**: `pFBB84(LT_n) ≥ (1/4)(n - 1)`. -/
theorem fBB84CostPerfect_ltFn_ge (n : ℕ) :
    (1 / 4 : ℝ) * ((n : ℝ) - 1) ≤ fBB84CostPerfect (ltFn n) := by
  have hr := minZeroPatternRank_ltFn n
  have h := fBB84CostPerfect_ge_quarter_log_rank (ltFn n) (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow_sub_one] at h
  exact h

/-- **Less-Than CDS (`ppCDS`)**: `ppCDS̄(LT_n) ≥ n / 4` for all `0 ≤ ε < 1/2`. -/
theorem ppCDSRandomness_ltFn_ge (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (n : ℝ) / 4 ≤ ppCDSRandomness (ltFn n) ε := by
  have hr := minZeroPatternRank_ltFn n
  have h := ppCDSRandomness_ge_quarter_log_rank (ltFn n) hε0 hε (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow] at h
  exact h

/-- **Less-Than (`main.tex` L940, full rescue for ALL `n : ℕ`)**: `FR₁(LT_n) ≥ n / 4`. -/
theorem fRoutingCostOne_ltFn_ge (n : ℕ) : (n : ℝ) / 4 ≤ fRoutingCostOne (ltFn n) := by
  obtain ⟨P₀, hP₀⟩ := exists_fRoutingCorrect_zero_zero (ltFn n)
  have hP₀' : IsFRoutingCorrect P₀ (ltFn n) (1 / 20) 0 :=
    ⟨fun x y hxy => let ⟨D, hD⟩ := hP₀.1 x y hxy; ⟨D, by linarith⟩, hP₀.2⟩
  refine le_csInf ⟨P₀.entanglementCost, P₀, hP₀', rfl⟩ ?_
  rintro c ⟨P, hP, rfl⟩
  rcases n with _ | _ | k
  · simp only [Nat.cast_zero, zero_div]
    exact P.entanglementCost_nonneg
  · have hd2 : 2 ≤ P.resourceSchmidtRank :=
      fRouting_one_sided_schmidtRank_ge_two (Or.inr hP)
        (fun _ => true) (fun _ => false) (fun _ => true)
        (by simp [ltFn, bitVecToNat]) (by simp [ltFn, bitVecToNat])
    have hlog : (1 : ℝ) ≤ P.entanglementCost := by
      rw [NLQCProtocol.entanglementCost_eq, ← Real.logb_self_eq_one one_lt_two]
      exact Real.logb_le_logb_of_le one_lt_two two_pos (by exact_mod_cast hd2)
    norm_num; linarith
  · have hε₀ : (1 / 20 : ℝ) < 1 - (Fintype.card Bool : ℝ)⁻¹ := by norm_num
    have hmatch : MatchesZeroPattern (Matrix.of (fRoutingStructureFn P.swapOutputs))
        (fun p => !(ltFn (k + 2) p)) :=
      fRoutingStructureFn_eq_zero_iff hε₀ (isFRoutingCorrect_swapOutputs hP)
    have hrank_sub : 2 ^ (k + 2) - 1 ≤ P.resourceSchmidtRank ^ 4 := by
      rw [← minZeroPatternRank_not_ltFn (k + 2), ← P.resourceSchmidtRank_swapOutputs]
      exact le_trans (minZeroPatternRank_le_of_matches hmatch)
        (rank_fRoutingStructureFn_le P.swapOutputs)
    have hrank : 2 ^ (k + 2) ≤ P.resourceSchmidtRank ^ 4 :=
      two_pow_le_pow_four_of_sub_one_le (by omega) hrank_sub
    have hlog : Real.logb 2 ((2 ^ (k + 2) : ℕ) : ℝ) ≤
        Real.logb 2 ((P.resourceSchmidtRank : ℝ) ^ 4) := by
      refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
      exact_mod_cast hrank
    rw [Real.logb_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] at hlog
    rw [NLQCProtocol.entanglementCost_eq]
    push_cast at hlog ⊢
    linarith

/-- **Less-Than CDS (`pcCDS`)**: `pcCDS̄(LT_n) ≥ n / 4` for all `n : ℕ` and `0 ≤ δ ≤ 1/400`. -/
theorem pcCDSRandomness_ltFn_ge (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 400) :
    (n : ℝ) / 4 ≤ pcCDSRandomness (ltFn n) δ :=
  le_trans (fRoutingCostOne_ltFn_ge n) (pcCDSRandomness_ge_fRoutingCostOne (ltFn n) hδ0 hδ)

/-- **Set-Disjointness (`main.tex` L951)**: `FR₀(DISJ_n) ≥ n / 4`. -/
theorem fRoutingCostZero_disjFn_ge (n : ℕ) : (n : ℝ) / 4 ≤ fRoutingCostZero (disjFn n) := by
  have hr := minZeroPatternRank_disjFn n
  have h := fRoutingCostZero_ge_quarter_log_rank (disjFn n) (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow] at h
  exact h

/-- **Set-Disjointness (`main.tex` L951)**: `pFBB84(DISJ_n) ≥ (1/4)(n - 1)`. -/
theorem fBB84CostPerfect_disjFn_ge (n : ℕ) :
    (1 / 4 : ℝ) * ((n : ℝ) - 1) ≤ fBB84CostPerfect (disjFn n) := by
  have hr := minZeroPatternRank_disjFn n
  have h := fBB84CostPerfect_ge_quarter_log_rank (disjFn n) (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow_sub_one] at h
  exact h

/-- **Set-Disjointness CDS**: `ppCDS̄(DISJ_n) ≥ n / 4` for all `0 ≤ ε < 1/2`. -/
theorem ppCDSRandomness_disjFn_ge (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (n : ℝ) / 4 ≤ ppCDSRandomness (disjFn n) ε := by
  have hr := minZeroPatternRank_disjFn n
  have h := ppCDSRandomness_ge_quarter_log_rank (disjFn n) hε0 hε (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow] at h
  exact h

/-- **Set-Intersection (`main.tex` L955)**: `FR₁(INT_n) ≥ n / 4`. -/
theorem fRoutingCostOne_intFn_ge (n : ℕ) : (n : ℝ) / 4 ≤ fRoutingCostOne (intFn n) := by
  have hr := minZeroPatternRank_not_intFn n
  have h := fRoutingCostOne_ge_quarter_log_rank (intFn n) (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow] at h
  exact h

/-- **Set-Intersection `f`-BB84**: `pFBB84(INT_n) ≥ (1/4)(n - 1)`. -/
theorem fBB84CostPerfect_intFn_ge (n : ℕ) :
    (1 / 4 : ℝ) * ((n : ℝ) - 1) ≤ fBB84CostPerfect (intFn n) := by
  have hr := minZeroPatternRank_not_intFn n
  have h := fBB84CostPerfect_ge_quarter_log_rank_neg (intFn n) (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow_sub_one] at h
  exact h

/-- **Set-Intersection CDS**: `pcCDS̄(INT_n) ≥ n / 4` for all `0 ≤ δ < 1/4`. -/
theorem pcCDSRandomness_intFn_ge (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 4) :
    (n : ℝ) / 4 ≤ pcCDSRandomness (intFn n) δ := by
  have hr := minZeroPatternRank_not_intFn n
  have h := pcCDSRandomness_ge_quarter_log_rank (intFn n) hδ0 hδ (by rw [hr]; positivity)
  rw [hr, quarter_logb_two_pow] at h
  exact h

end Section4LowerBounds

/-! ### Appendix A `Ω(1)` Lower Bounds (`table:FRbounds`) -/

section TableOmegaOneBounds

private theorem fRoutingCostZero_ge_one_of_nonconst {X Y : Type} [Finite X]
    {f : X × Y → Bool} (x₀ : X) (y₀ y₁ : Y) (hf0 : f (x₀, y₀) = false) (hf1 : f (x₀, y₁) = true) :
    (1 : ℝ) ≤ fRoutingCostZero f := by
  obtain ⟨P₀, hP₀⟩ := exists_fRoutingCorrect_zero_zero f
  have hP₀' : IsFRoutingCorrect P₀ f 0 (1 / 20) :=
    ⟨hP₀.1, fun x y hxy => let ⟨D, hD⟩ := hP₀.2 x y hxy; ⟨D, by linarith⟩⟩
  refine le_csInf ⟨P₀.entanglementCost, P₀, hP₀', rfl⟩ ?_
  rintro c ⟨P, hP, rfl⟩
  have hd2 := fRouting_one_sided_schmidtRank_ge_two (Or.inl hP) x₀ y₀ y₁ hf0 hf1
  rw [NLQCProtocol.entanglementCost_eq, ← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two two_pos (by exact_mod_cast hd2)

private theorem fRoutingCostOne_ge_one_of_nonconst {X Y : Type} [Finite X]
    {f : X × Y → Bool} (x₀ : X) (y₀ y₁ : Y) (hf0 : f (x₀, y₀) = false) (hf1 : f (x₀, y₁) = true) :
    (1 : ℝ) ≤ fRoutingCostOne f := by
  obtain ⟨P₀, hP₀⟩ := exists_fRoutingCorrect_zero_zero f
  have hP₀' : IsFRoutingCorrect P₀ f (1 / 20) 0 :=
    ⟨fun x y hxy => let ⟨D, hD⟩ := hP₀.1 x y hxy; ⟨D, by linarith⟩, hP₀.2⟩
  refine le_csInf ⟨P₀.entanglementCost, P₀, hP₀', rfl⟩ ?_
  rintro c ⟨P, hP, rfl⟩
  have hd2 := fRouting_one_sided_schmidtRank_ge_two (Or.inr hP) x₀ y₀ y₁ hf0 hf1
  rw [NLQCProtocol.entanglementCost_eq, ← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two two_pos (by exact_mod_cast hd2)

/-- `FR₁(EQ_n) ≥ 1` (`Ω(1)` in `table:FRbounds`) for every `n ≥ 1`. -/
theorem fRoutingCostOne_eqFn_ge_one {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ fRoutingCostOne (eqFn n) :=
  fRoutingCostOne_ge_one_of_nonconst (fun _ => false) (fun _ => true) (fun _ => false)
    (by
      have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := fun h => by
        have := congrFun h ⟨0, by omega⟩; simp at this
      simp [eqFn, hne])
    (by simp [eqFn])

/-- `FR₀(NEQ_n) ≥ 1` (`Ω(1)` in `table:FRbounds`) for every `n ≥ 1`. -/
theorem fRoutingCostZero_neqFn_ge_one {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ fRoutingCostZero (neqFn n) :=
  fRoutingCostZero_ge_one_of_nonconst (fun _ => false) (fun _ => false) (fun _ => true)
    (by simp [neqFn, eqFn])
    (by
      have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := fun h => by
        have := congrFun h ⟨0, by omega⟩; simp at this
      simp [neqFn, eqFn, hne])

/-- `FR₁(DISJ_n) ≥ 1` (`Ω(1)` in `table:FRbounds`) for every `n ≥ 1`. -/
theorem fRoutingCostOne_disjFn_ge_one {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ fRoutingCostOne (disjFn n) :=
  fRoutingCostOne_ge_one_of_nonconst (fun _ => true) (fun _ => true) (fun _ => false)
    (by
      simp only [disjFn, decide_eq_false_iff_not, not_forall]
      exact ⟨⟨0, by omega⟩, by simp⟩)
    (by simp [disjFn])

/-- `FR₀(INT_n) ≥ 1` (`Ω(1)` in `table:FRbounds`) for every `n ≥ 1`. -/
theorem fRoutingCostZero_intFn_ge_one {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ fRoutingCostZero (intFn n) :=
  fRoutingCostZero_ge_one_of_nonconst (fun _ => true) (fun _ => false) (fun _ => true)
    (by simp [intFn, disjFn])
    (by
      simp only [intFn, disjFn, Bool.not_eq_true', decide_eq_false_iff_not, not_forall]
      exact ⟨⟨0, by omega⟩, by simp⟩)

end TableOmegaOneBounds

/-! ### Joint-Hypothesis Non-Vacuity Witnesses on `n = 2` (`|X| = |Y| = 4`) -/

section NonVacuityWitnesses

/-- Non-degenerate `n = 2` (`|X| = |Y| = 4`) joint-hypothesis witness for `f`-routing: the explicit
teleportation protocol `teleportFRoutingProtocol (eqFn 2)` is `(0, 0)`-diamond-correct and
`(0, 0)`-fidelity-correct with entanglement cost `≥ 1/2` (in fact `4` qubits of entanglement). -/
theorem nonvacuity_fRouting_eq2 :
    ∃ P : NLQCProtocol (Fin 2 → Bool) (Fin 2 → Bool) Bool,
      IsFRoutingDiamondCorrect P (eqFn 2) 0 0 ∧
      IsFRoutingCorrect P (eqFn 2) 0 0 ∧
      (1 / 2 : ℝ) ≤ P.entanglementCost := by
  have hcorr : IsFRoutingCorrect (teleportFRoutingProtocol (eqFn 2)) (eqFn 2) 0 0 :=
    isFRoutingCorrect_of_diamond (le_refl 0) (le_refl 0)
      (isFRoutingDiamondCorrect_teleport (eqFn 2))
  refine ⟨teleportFRoutingProtocol (eqFn 2), isFRoutingDiamondCorrect_teleport (eqFn 2),
    hcorr, ?_⟩
  have h := entanglementCost_ge_quarter_log_rank_zero (by norm_num) hcorr
    (by rw [minZeroPatternRank_eqFn]; norm_num)
  rw [minZeroPatternRank_eqFn, quarter_logb_two_pow] at h
  norm_num at h ⊢
  linarith

/-- Non-degenerate `n = 2` (`|X| = |Y| = 4`) joint-hypothesis witness for `f`-BB84: the explicit
teleportation protocol `teleportFBB84Protocol (disjFn 2)` is `0`-correct with entanglement cost
`≥ 1/4`. -/
theorem nonvacuity_fBB84_disj2 :
    ∃ P : NLQCProtocol (Fin 2 → Bool) (Fin 2 → Bool) Bool,
      IsFBB84Correct P (disjFn 2) 0 ∧
      (1 / 4 : ℝ) ≤ P.entanglementCost := by
  refine ⟨teleportFBB84Protocol (disjFn 2), isFBB84Correct_teleport (disjFn 2), ?_⟩
  have h := entanglementCost_ge_quarter_log_rank_fBB84 (isFBB84Correct_teleport (disjFn 2))
    (by rw [minZeroPatternRank_disjFn]; norm_num)
  rw [minZeroPatternRank_disjFn, quarter_logb_two_pow_sub_one] at h
  norm_num at h ⊢
  linarith

/-- Non-degenerate `n = 2` (`|X| = |Y| = 4`) joint-hypothesis witness for classical CDS and
quantum CDQS (Theorems 13 & 14): `otpCDSProtocol 1 (gtFn 2)` is `(0, 0)`-correct and secure,
lifts to a `(0, 0)`-CDQS protocol hiding `1` qubit, and satisfies randomness cost `≥ 1/2`. -/
theorem nonvacuity_cds_cdqs_gt2 :
    ∃ C : CDSProtocol (Fin 2 → Bool) (Fin 2 → Bool) ((Fin 1 → Bool) × (Fin 1 → Bool)),
      IsCDSCorrect C (gtFn 2) 0 ∧
      IsCDSSecure C (gtFn 2) 0 ∧
      IsCDQSCorrect (cdsToCDQS C) (gtFn 2) 0 ∧
      IsCDQSSecure (cdsToCDQS C) (gtFn 2) 0 ∧
      (1 / 2 : ℝ) ≤ C.randomnessCost := by
  refine ⟨otpCDSProtocol 1 (gtFn 2), isCDSCorrect_otp 1 (gtFn 2), isCDSSecure_otp 1 (gtFn 2),
    ?_, cds_to_cdqs_secure (isCDSSecure_otp 1 (gtFn 2)), ?_⟩
  · have h := cds_to_cdqs_correct_sharp (isCDSCorrect_otp 1 (gtFn 2))
    simpa using h
  · have h := ppCDSRandomness_gtFn_ge 2 (le_refl 0) (by norm_num)
    have hle : ppCDSRandomness (gtFn 2) 0 ≤ (otpCDSProtocol 1 (gtFn 2)).randomnessCost :=
      csInf_le ⟨0, by rintro _ ⟨C, _, _, rfl⟩; exact C.randomnessCost_nonneg⟩
        ⟨otpCDSProtocol 1 (gtFn 2), isCDSCorrect_otp 1 (gtFn 2), isCDSSecure_otp 1 (gtFn 2), rfl⟩
    norm_num at h ⊢
    linarith

end NonVacuityWitnesses

end Papers.arxiv_2402_18647
