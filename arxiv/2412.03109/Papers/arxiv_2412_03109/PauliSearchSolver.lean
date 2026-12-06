module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, "Pauli quantum computing:
   $I$ as $|0\rangle$ and $X$ as $|1\rangle$", arXiv:2412.03109,
   https://arxiv.org/abs/2412.03109. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2412_03109.PauliSearch
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# $\mathbb{F}_2$ Linear Solver and Theorem 3: Searching by Pauli Searching Oracle (Section 3.3)

This module completes Section 3.3 (`main.tex:272-283`) of Zhong-Xia Shang, *"Pauli quantum
computing: $I$ as $|0\rangle$ and $X$ as $|1\rangle$"* (`arXiv:2412.03109`):

* A fully computable $\mathbb{F}_2$ Gauss–Jordan elimination solver (`solveLinearSystemF2`) with an
  explicit bit-operation counter (`pauliSearchBitOps`) proved to be $\mathcal{O}(n^3)$ for
  $T = \mathcal{O}(n)$ measurement samples.
* The stabilizer-commutation characterization of the linear system (`main.tex:278-280`):
  $\bar{X}(r)$ commutes with $X^{\beta_0} \otimes Q_{\bar{\beta}}$ iff
  $\beta_0 \oplus (\bar{\beta} \cdot r) = 0$.
* **Theorem 3** (`theorem_pauli_search`, `theorem_pauli_search_high_prob`, `main.tex:281-283`):
  given access to any Pauli searching oracle $\mathcal{C}_{\mathrm{search}}$ with $\eta = 1/3$
  producing $\rho_{\mathrm{out}}$ of Eq. `\label{oott}` (realized unconditionally by
  `pauliSearchOracle x`), $T = 3n + 4$ queries ($\mathcal{O}(n)$) and
  $\mathcal{O}(n^3) = \mathcal{O}(\mathrm{poly}(n))$ classical bit operations recover the unique
  target $x$ with probability $> 2/3$ (and with probability $\ge 1 - \delta$ using
  $T = 3n + 4\lceil \log_2(1/\delta) \rceil$ queries).

## Main definitions

* `GaussState`, `extractPivot`, `elimRow`, `gaussStep`, `solveLinearSystemF2`: computable
  $\mathbb{F}_2$ Gauss–Jordan elimination over `Bool × (Fin n → Bool)`.
* `pauliSearchQueryCount`, `pauliSearchPostProcess`, `pauliSearchBitOps`: $T$-sample classical
  post-processing algorithm and explicit bit-operation complexity bound.
* `searchSampleProb`: exact $T$-fold product distribution of $X$-basis measurements on
  $\rho_{\mathrm{out}}$.

## Main results

* `logicalX_comm_iff`: commutation of $\bar{X}(r)$ with $X^{\beta_0} \otimes Q_{\bar{\beta}}$ is
  equivalent to Eq. `\label{ste}` (`main.tex:278-280`).
* `solveLinearSystemF2_eq_some_of_trivial_kernel`: soundness and completeness of the computable
  $\mathbb{F}_2$ solver whenever the equation list has trivial right-kernel.
* `sum_searchSampleProb_fail_le`: union-bound failure probability
  $\le (2^n - 1)(3/4)^T$.
* `theorem_pauli_search`, `theorem_pauli_search_high_prob`: **Theorem 3** (`main.tex:281-283`)
  with explicit $\mathcal{O}(n)$ query complexity and $\mathcal{O}(n^3)$ classical time complexity.
* `pauliSearchQueryCount_isBigO`, `pauliSearchBitOps_isBigO`: `Asymptotics.IsBigO` witnesses.
-/

public section

namespace Papers.arxiv_2412_03109

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker

/-! ### Stabilizer commutation characterization of the linear system (`main.tex:278-280`) -/

/-- Commutation characterization (`main.tex:278-280`): the logical operator
$\bar{X}(r) = Z \otimes Z^{r_1} \otimes \dots \otimes Z^{r_n}$ commutes with
$X^{\beta_0} \otimes Q_{\bar{\beta}}$ if and only if
$\beta_0 \oplus (\bar{\beta} \cdot r) = 0$. -/
theorem logicalX_comm_iff {n : ℕ} (r : Fin n → Bool) (β : Bool × (Fin n → Bool)) :
    let Qβ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
      (if β.1 then pauliX else 1) ⊗ₖ pauliXPow β.2
    logicalX r * Qβ = Qβ * logicalX r ↔ (β.1 ^^ (β.2 ⬝ᵥ r)) = false := by
  intro Qβ
  have hmul : logicalX r * Qβ = (signVal (β.1 ^^ (β.2 ⬝ᵥ r)) : ℂ) • (Qβ * logicalX r) := by
    have hZ : pauliZ * (if β.1 then pauliX else 1) =
        (signVal β.1 : ℂ) • ((if β.1 then pauliX else 1) * pauliZ) := by
      cases β.1
      · simp [signVal_false]
      · ext a b
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_bool,
          Fintype.sum_bool]
        cases a <;> cases b <;> simp [pauliX_apply, pauliZ_apply, signVal_true]
    have hZn : pauliZPow r * pauliXPow β.2 =
        (signVal (β.2 ⬝ᵥ r) : ℂ) • (pauliXPow β.2 * pauliZPow r) := by
      ext y z
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      simp only [pauliZPow_apply, pauliXPow_apply]
      rw [Finset.sum_eq_single y (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
      rw [Finset.sum_eq_single z (fun w _ hw => by simp [hw]) (by simp)]
      simp only [↓reduceIte]
      by_cases h : z = y + β.2
      · subst h
        have hdot : r ⬝ᵥ (y + β.2) = ((r ⬝ᵥ y) ^^ (r ⬝ᵥ β.2)) := by
          rw [dotProduct_add]; rfl
        simp only [↓reduceIte, hdot, signVal_xor, dotProduct_comm r β.2, Complex.ofReal_mul]
        have hsq : (signVal (β.2 ⬝ᵥ r) : ℂ) * (signVal (β.2 ⬝ᵥ r) : ℂ) = 1 := by
          cases (β.2 ⬝ᵥ r) <;> simp [signVal]
        calc
          (signVal (r ⬝ᵥ y) : ℂ) * 1
            = (signVal (r ⬝ᵥ y) : ℂ) * ((signVal (β.2 ⬝ᵥ r) : ℂ) * (signVal (β.2 ⬝ᵥ r) : ℂ)) := by
                rw [hsq]
          _ = (signVal (β.2 ⬝ᵥ r) : ℂ) * (1 * ((signVal (r ⬝ᵥ y) : ℂ) *
                (signVal (β.2 ⬝ᵥ r) : ℂ))) := by ring
      · simp [h]
    rw [logicalX_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, hZ, hZn, smul_kronecker,
      kronecker_smul, smul_smul, ← Complex.ofReal_mul, ← signVal_xor]
  constructor
  · intro hcomm
    rw [hcomm] at hmul
    have hdiag : (Qβ * logicalX r) (false, (0 : Fin n → Bool)) (β.1, β.2) ≠ 0 := by
      rw [logicalX_eq, Matrix.mul_apply]
      simp only [Qβ, kroneckerMap_apply, pauliZPow_apply, pauliXPow_apply,
        Fintype.sum_prod_type, Fintype.sum_bool, zero_add]
      rw [Finset.sum_eq_single β.2 (fun y _ hy => by simp [hy]) (by simp)]
      rw [Finset.sum_eq_single β.2 (fun y _ hy => by simp [hy]) (by simp)]
      have hsz : (signVal (r ⬝ᵥ β.2) : ℂ) ≠ 0 := by cases (r ⬝ᵥ β.2) <;> simp [signVal]
      cases β.1 <;> simp [pauliX_apply, pauliZ_apply, hsz]
    have h1 := congrFun (congrFun hmul (false, (0 : Fin n → Bool))) (β.1, β.2)
    rw [Matrix.smul_apply, smul_eq_mul] at h1
    have hsign : (signVal (β.1 ^^ (β.2 ⬝ᵥ r)) : ℂ) = 1 := by
      have h1' : (signVal (β.1 ^^ (β.2 ⬝ᵥ r)) : ℂ) *
          (Qβ * logicalX r) (false, (0 : Fin n → Bool)) (β.1, β.2) =
          1 * (Qβ * logicalX r) (false, (0 : Fin n → Bool)) (β.1, β.2) := by
        rw [one_mul]; exact h1.symm
      exact mul_right_cancel₀ hdiag h1'
    cases hp : (β.1 ^^ (β.2 ⬝ᵥ r))
    · rfl
    · rw [hp, signVal_true, Complex.ofReal_neg, Complex.ofReal_one] at hsign
      norm_num at hsign
  · intro hp
    rw [hmul, hp, signVal_false, Complex.ofReal_one, one_smul]

/-! ### Computable $\mathbb{F}_2$ Gauss–Jordan elimination with explicit bit-op counter -/

/-- State of computable $\mathbb{F}_2$ Gauss–Jordan elimination over `Bool × (Fin n → Bool)`. -/
@[ext]
structure GaussState (n : ℕ) where
  /-- Pivots found so far, pairing pivot column index with its reduced equation `(rhs, row)`. -/
  pivots : List (Fin n × (Bool × (Fin n → Bool)))
  /-- Remaining unpivoted equations. -/
  rem : List (Bool × (Fin n → Bool))
  /-- Cumulative elementary bit operations performed so far. -/
  ops : ℕ

/-- Extract the first equation in `rows` whose `c`-th entry is `true`, returning it together with
the remaining equations in order. -/
def extractPivot {n : ℕ} (c : Fin n) :
    List (Bool × (Fin n → Bool)) →
      Option ((Bool × (Fin n → Bool)) × List (Bool × (Fin n → Bool)))
  | [] => none
  | e :: rest =>
    if e.2 c then some (e, rest)
    else (extractPivot c rest).map fun pr => (pr.1, e :: pr.2)

/-- Eliminate column `c` from equation `e` using pivot equation `p`. -/
def elimRow {n : ℕ} (c : Fin n) (p e : Bool × (Fin n → Bool)) : Bool × (Fin n → Bool) :=
  if e.2 c then (xor e.1 p.1, e.2 + p.2) else e

/-- One column-elimination step of $\mathbb{F}_2$ Gauss–Jordan elimination on column `c`. -/
def gaussStep {n : ℕ} (st : GaussState n) (c : Fin n) : GaussState n :=
  match extractPivot c st.rem with
  | none =>
    { pivots := st.pivots
      rem := st.rem
      ops := st.ops + st.rem.length }
  | some (p, rem') =>
    let rem'' := rem'.map (elimRow c p)
    let pivots' := st.pivots.map fun cp => (cp.1, elimRow c p cp.2)
    { pivots := (c, p) :: pivots'
      rem := rem''
      ops := st.ops + st.rem.length + (rem'.length + st.pivots.length) * (n + 2) }

/-- Run $\mathbb{F}_2$ Gauss–Jordan elimination across all columns `0, ..., n - 1`. -/
def runGaussF2 {n : ℕ} (rows : List (Bool × (Fin n → Bool))) : GaussState n :=
  (List.finRange n).foldl gaussStep { pivots := [], rem := rows, ops := 0 }

/-- Read the entry for coordinate `c` from a list of reduced pivot rows. -/
def lookupPivot {n : ℕ} (pivots : List (Fin n × (Bool × (Fin n → Bool)))) (c : Fin n) : Bool :=
  match pivots.find? (fun cp => cp.1 == c) with
  | some (_, (b, _)) => b
  | none => false

/-- Computable $\mathbb{F}_2$ linear system solver returning `some x` when all $n$ columns obtain
pivots, and `none` otherwise. -/
def solveLinearSystemF2 {n : ℕ} (rows : List (Bool × (Fin n → Bool))) : Option (Fin n → Bool) :=
  let st := runGaussF2 rows
  if st.pivots.length = n then some (lookupPivot st.pivots) else none

/-- Total classical bit operations used by `solveLinearSystemF2 rows` (elimination plus
back-readout). -/
def solveLinearSystemF2Ops {n : ℕ} (rows : List (Bool × (Fin n → Bool))) : ℕ :=
  (runGaussF2 rows).ops + n * n

/-! ### Invariants, soundness, completeness, and bit-op bound for `solveLinearSystemF2` -/

private theorem extractPivot_none {n : ℕ} {c : Fin n} {rows : List (Bool × (Fin n → Bool))}
    (h : extractPivot c rows = none) :
    ∀ e ∈ rows, e.2 c = false := by
  induction rows with
  | nil => intro e he; cases he
  | cons a rest ih =>
    simp only [extractPivot] at h
    cases hac : a.2 c
    · simp only [hac, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at h
      intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hac
      · exact ih h e hrest
    · simp [hac] at h

private theorem extractPivot_some {n : ℕ} {c : Fin n} {rows rem' : List (Bool × (Fin n → Bool))}
    {p : Bool × (Fin n → Bool)} (h : extractPivot c rows = some (p, rem')) :
    p.2 c = true ∧
      p ∈ rows ∧
      (∀ e ∈ rem', e ∈ rows) ∧
      (∀ e ∈ rows, e = p ∨ e ∈ rem') ∧
      rem'.length + 1 = rows.length := by
  induction rows generalizing rem' with
  | nil => simp [extractPivot] at h
  | cons a rest ih =>
    simp only [extractPivot] at h
    cases hac : a.2 c
    · simp only [hac, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨p', r'⟩, hr', hpair⟩
      injection hpair with hp hrem
      subst hp; subst hrem
      rcases ih hr' with ⟨hp_true, hp_mem, hsub, hcov, hlen⟩
      refine ⟨hp_true, List.mem_cons_of_mem _ hp_mem, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub e hr)
      · intro e he
        rcases List.mem_cons.mp he with rfl | hr
        · exact Or.inr List.mem_cons_self
        · rcases hcov e hr with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · simp [hlen]
    · simp only [hac, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨hac, List.mem_cons_self, fun e he => List.mem_cons_of_mem _ he, ?_, by simp⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr hr

private theorem elimRow_apply_self {n : ℕ} {c : Fin n} {p e : Bool × (Fin n → Bool)}
    (hp : p.2 c = true) :
    (elimRow c p e).2 c = false := by
  unfold elimRow
  cases hec : e.2 c
  · simp [hec]
  · simp only [↓reduceIte]
    change xor (e.2 c) (p.2 c) = false
    rw [hec, hp]
    rfl

private theorem elimRow_apply_of_pivot_false {n : ℕ} {c j : Fin n} {p e : Bool × (Fin n → Bool)}
    (hpj : p.2 j = false) :
    (elimRow c p e).2 j = e.2 j := by
  unfold elimRow
  split_ifs
  · change xor (e.2 j) (p.2 j) = e.2 j
    rw [hpj, Bool.xor_false]
  · rfl

private theorem elimRow_dotProduct_eq {n : ℕ} {c : Fin n} {p e : Bool × (Fin n → Bool)}
    {x : Fin n → Bool} (hp : p.2 ⬝ᵥ x = p.1) (he : e.2 ⬝ᵥ x = e.1) :
    (elimRow c p e).2 ⬝ᵥ x = (elimRow c p e).1 := by
  unfold elimRow
  split_ifs
  · change (e.2 + p.2) ⬝ᵥ x = xor e.1 p.1
    rw [add_dotProduct]
    change xor (e.2 ⬝ᵥ x) (p.2 ⬝ᵥ x) = xor e.1 p.1
    rw [he, hp]
  · exact he

private theorem elimRow_dotProduct_false_iff {n : ℕ} {c : Fin n} {p e : Bool × (Fin n → Bool)}
    {w : Fin n → Bool} (hp : p.2 ⬝ᵥ w = false) :
    (elimRow c p e).2 ⬝ᵥ w = false ↔ e.2 ⬝ᵥ w = false := by
  unfold elimRow
  split_ifs
  · change (e.2 + p.2) ⬝ᵥ w = false ↔ e.2 ⬝ᵥ w = false
    rw [add_dotProduct]
    change xor (e.2 ⬝ᵥ w) (p.2 ⬝ᵥ w) = false ↔ e.2 ⬝ᵥ w = false
    rw [hp, Bool.xor_false]
  · rfl

private structure GaussInv {n : ℕ} (rows : List (Bool × (Fin n → Bool)))
    (done : List (Fin n)) (st : GaussState n) : Prop where
  len_eq : st.pivots.length + st.rem.length = rows.length
  ops_le : st.ops ≤ done.length * (rows.length * (n + 3))
  pivots_sub : ∀ cp ∈ st.pivots, cp.1 ∈ done
  pivots_nodup : (st.pivots.map Prod.fst).Nodup
  pivot_diag : ∀ cp ∈ st.pivots, cp.2.2 cp.1 = true
  pivot_off : ∀ cp₁ ∈ st.pivots, ∀ cp₂ ∈ st.pivots, cp₁.1 ≠ cp₂.1 → cp₁.2.2 cp₂.1 = false
  rem_zero : ∀ e ∈ st.rem, ∀ c ∈ done, e.2 c = false
  sol_pres : ∀ x : Fin n → Bool, (∀ e ∈ rows, e.2 ⬝ᵥ x = e.1) →
    (∀ cp ∈ st.pivots, cp.2.2 ⬝ᵥ x = cp.2.1) ∧ (∀ e ∈ st.rem, e.2 ⬝ᵥ x = e.1)
  ker_iff : ∀ w : Fin n → Bool,
    (∀ e ∈ rows, e.2 ⬝ᵥ w = false) ↔
      ((∀ cp ∈ st.pivots, cp.2.2 ⬝ᵥ w = false) ∧ (∀ e ∈ st.rem, e.2 ⬝ᵥ w = false))

private theorem gaussInv_init {n : ℕ} (rows : List (Bool × (Fin n → Bool))) :
    GaussInv rows [] { pivots := [], rem := rows, ops := 0 } := by
  refine ⟨by simp, by simp, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro cp hcp; cases hcp
  · intro cp hcp; cases hcp
  · intro cp₁ hcp₁; cases hcp₁
  · intro e _ c hc; cases hc
  · intro x hx; exact ⟨(fun cp hcp => by cases hcp), hx⟩
  · intro w; exact ⟨fun hw => ⟨(fun cp hcp => by cases hcp), hw⟩, fun h => h.2⟩

private theorem gaussInv_step {n : ℕ} {rows : List (Bool × (Fin n → Bool))}
    {done : List (Fin n)} {st : GaussState n} {c : Fin n}
    (hinv : GaussInv rows done st) (hc : c ∉ done) :
    GaussInv rows (c :: done) (gaussStep st c) := by
  unfold gaussStep
  cases hex : extractPivot c st.rem with
  | none =>
    have hnone := extractPivot_none hex
    refine ⟨hinv.len_eq, ?_, ?_, hinv.pivots_nodup, hinv.pivot_diag, hinv.pivot_off, ?_,
      hinv.sol_pres, hinv.ker_iff⟩
    · dsimp only
      have hlen := hinv.len_eq
      have hrem_le : st.rem.length ≤ rows.length := by omega
      have hops := hinv.ops_le
      simp only [List.length_cons]
      nlinarith
    · intro cp hcp
      exact List.mem_cons_of_mem _ (hinv.pivots_sub cp hcp)
    · intro e he j hj
      rcases List.mem_cons.mp hj with rfl | hdone
      · exact hnone e he
      · exact hinv.rem_zero e he j hdone
  | some pr =>
    rcases pr with ⟨p, rem'⟩
    rcases extractPivot_some hex with ⟨hp_true, hp_mem, hrem'_sub, hrem_cov, hrem'_len⟩
    have hp_done : ∀ j ∈ done, p.2 j = false := fun j hj => hinv.rem_zero p hp_mem j hj
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      simp only [List.length_cons, List.length_map]
      have hlen := hinv.len_eq
      omega
    · dsimp only
      have hlen := hinv.len_eq
      have hrem_le : st.rem.length ≤ rows.length := by omega
      have hsum_le : rem'.length + st.pivots.length ≤ rows.length := by omega
      have hops := hinv.ops_le
      simp only [List.length_cons]
      nlinarith
    · intro cp hcp
      dsimp only at hcp
      rcases List.mem_cons.mp hcp with rfl | hmap
      · exact List.mem_cons_self
      · rcases List.mem_map.mp hmap with ⟨cp0, hcp0, rfl⟩
        exact List.mem_cons_of_mem _ (hinv.pivots_sub cp0 hcp0)
    · dsimp only
      rw [List.map_cons, List.nodup_cons]
      have hmap_fst : (st.pivots.map fun cp => (cp.1, elimRow c p cp.2)).map Prod.fst =
          st.pivots.map Prod.fst := by
        rw [List.map_map]; rfl
      rw [hmap_fst]
      refine ⟨?_, hinv.pivots_nodup⟩
      intro hc_mem
      rcases List.mem_map.mp hc_mem with ⟨cp, hcp, hcp1⟩
      have hmem := hinv.pivots_sub cp hcp
      rw [hcp1] at hmem
      exact hc hmem
    · intro cp hcp
      dsimp only at hcp
      rcases List.mem_cons.mp hcp with rfl | hmap
      · exact hp_true
      · rcases List.mem_map.mp hmap with ⟨cp0, hcp0, rfl⟩
        dsimp only
        rw [elimRow_apply_of_pivot_false (hp_done cp0.1 (hinv.pivots_sub cp0 hcp0))]
        exact hinv.pivot_diag cp0 hcp0
    · intro cp₁ hcp₁ cp₂ hcp₂ hne
      dsimp only at hcp₁ hcp₂
      rcases List.mem_cons.mp hcp₁ with rfl | hmap₁
      · rcases List.mem_cons.mp hcp₂ with rfl | hmap₂
        · exact (hne rfl).elim
        · rcases List.mem_map.mp hmap₂ with ⟨cp0, hcp0, rfl⟩
          exact hp_done cp0.1 (hinv.pivots_sub cp0 hcp0)
      · rcases List.mem_map.mp hmap₁ with ⟨cp0, hcp0, rfl⟩
        rcases List.mem_cons.mp hcp₂ with rfl | hmap₂
        · exact elimRow_apply_self hp_true
        · rcases List.mem_map.mp hmap₂ with ⟨cp0', hcp0', rfl⟩
          dsimp only at hne ⊢
          rw [elimRow_apply_of_pivot_false (hp_done cp0'.1 (hinv.pivots_sub cp0' hcp0'))]
          exact hinv.pivot_off cp0 hcp0 cp0' hcp0' hne
    · intro e he j hj
      dsimp only at he
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      rcases List.mem_cons.mp hj with rfl | hdone
      · exact elimRow_apply_self hp_true
      · rw [elimRow_apply_of_pivot_false (hp_done j hdone)]
        exact hinv.rem_zero e0 (hrem'_sub e0 he0) j hdone
    · intro x hx
      rcases hinv.sol_pres x hx with ⟨hpiv, hrem⟩
      have hpx : p.2 ⬝ᵥ x = p.1 := hrem p hp_mem
      refine ⟨?_, ?_⟩
      · intro cp hcp
        dsimp only at hcp
        rcases List.mem_cons.mp hcp with rfl | hmap
        · exact hpx
        · rcases List.mem_map.mp hmap with ⟨cp0, hcp0, rfl⟩
          exact elimRow_dotProduct_eq hpx (hpiv cp0 hcp0)
      · intro e he
        dsimp only at he
        rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
        exact elimRow_dotProduct_eq hpx (hrem e0 (hrem'_sub e0 he0))
    · intro w
      rw [hinv.ker_iff w]
      constructor
      · rintro ⟨hpiv, hrem⟩
        have hpw : p.2 ⬝ᵥ w = false := hrem p hp_mem
        refine ⟨?_, ?_⟩
        · intro cp hcp
          dsimp only at hcp
          rcases List.mem_cons.mp hcp with rfl | hmap
          · exact hpw
          · rcases List.mem_map.mp hmap with ⟨cp0, hcp0, rfl⟩
            exact (elimRow_dotProduct_false_iff hpw).mpr (hpiv cp0 hcp0)
        · intro e he
          dsimp only at he
          rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
          exact (elimRow_dotProduct_false_iff hpw).mpr (hrem e0 (hrem'_sub e0 he0))
      · rintro ⟨hpiv, hrem⟩
        have hpw : p.2 ⬝ᵥ w = false := hpiv (c, p) List.mem_cons_self
        refine ⟨?_, ?_⟩
        · intro cp0 hcp0
          have hmem : (cp0.1, elimRow c p cp0.2) ∈
              (c, p) :: st.pivots.map fun cp => (cp.1, elimRow c p cp.2) :=
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨cp0, hcp0, rfl⟩)
          exact (elimRow_dotProduct_false_iff hpw).mp (hpiv _ hmem)
        · intro e0 he0
          rcases hrem_cov e0 he0 with rfl | he0'
          · exact hpw
          · have hmem : elimRow c p e0 ∈ rem'.map (elimRow c p) :=
              List.mem_map.mpr ⟨e0, he0', rfl⟩
            exact (elimRow_dotProduct_false_iff hpw).mp (hrem _ hmem)

private theorem gaussInv_foldl {n : ℕ} (rows : List (Bool × (Fin n → Bool)))
    (cols done : List (Fin n)) (st : GaussState n)
    (hinv : GaussInv rows done st) (hnodup : cols.Nodup)
    (hdisj : ∀ c ∈ cols, c ∉ done) :
    GaussInv rows (cols.reverse ++ done) (cols.foldl gaussStep st) := by
  induction cols generalizing done st with
  | nil => simpa using hinv
  | cons c rest ih =>
    rw [List.nodup_cons] at hnodup
    have hc_not_done : c ∉ done := hdisj c List.mem_cons_self
    have hstep := gaussInv_step hinv hc_not_done
    have hdisj' : ∀ j ∈ rest, j ∉ c :: done := by
      intro j hj hmem
      rcases List.mem_cons.mp hmem with rfl | hdone
      · exact hnodup.1 hj
      · exact hdisj j (List.mem_cons_of_mem _ hj) hdone
    have hrec := ih (c :: done) (gaussStep st c) hstep hnodup.2 hdisj'
    simpa [List.foldl_cons, List.reverse_cons, List.append_assoc] using hrec

private theorem gaussInv_runGaussF2 {n : ℕ} (rows : List (Bool × (Fin n → Bool))) :
    GaussInv rows (List.finRange n).reverse (runGaussF2 rows) := by
  have h := gaussInv_foldl rows (List.finRange n) []
    { pivots := [], rem := rows, ops := 0 } (gaussInv_init rows)
    (List.nodup_finRange n) (fun _ _ h => by cases h)
  simpa [runGaussF2] using h

/-- Explicit polynomial bit-operation bound for `solveLinearSystemF2`:
$\mathrm{ops} \le |{\mathrm{rows}}| \cdot (n^2 + 3n) + n^2$. -/
theorem solveLinearSystemF2Ops_le {n : ℕ} (rows : List (Bool × (Fin n → Bool))) :
    solveLinearSystemF2Ops rows ≤ rows.length * (n * n + 3 * n) + n * n := by
  unfold solveLinearSystemF2Ops
  have hops := (gaussInv_runGaussF2 rows).ops_le
  rw [List.length_reverse, List.length_finRange] at hops
  nlinarith

private theorem list_nodup_fst_inj {α β : Type*} {l : List (α × β)}
    (hl : (l.map Prod.fst).Nodup) {a b : α × β} (ha : a ∈ l) (hb : b ∈ l) (hab : a.1 = b.1) :
    a = b := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp ha with rfl | ha' <;>
      rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exfalso; exact hl.1 (List.mem_map.mpr ⟨b, hb', hab.symm⟩)
    · exfalso; exact hl.1 (List.mem_map.mpr ⟨a, ha', hab⟩)
    · exact ih hl.2 ha' hb'

/-- **Soundness and completeness of `solveLinearSystemF2`**: if every equation in `rows` is
satisfied by `x` and `rows` has trivial right-kernel over $\mathbb{F}_2$, then
`solveLinearSystemF2 rows = some x`. -/
theorem solveLinearSystemF2_eq_some_of_trivial_kernel {n : ℕ}
    {rows : List (Bool × (Fin n → Bool))} {x : Fin n → Bool}
    (hsol : ∀ e ∈ rows, e.2 ⬝ᵥ x = e.1)
    (hker : ∀ w : Fin n → Bool, (∀ e ∈ rows, e.2 ⬝ᵥ w = false) → w = 0) :
    solveLinearSystemF2 rows = some x := by
  have hinv := gaussInv_runGaussF2 rows
  set st := runGaussF2 rows
  have hall_done : ∀ c : Fin n, c ∈ (List.finRange n).reverse := fun c =>
    List.mem_reverse.mpr (List.mem_finRange c)
  have hall_piv : ∀ c : Fin n, c ∈ st.pivots.map Prod.fst := by
    intro c₀
    by_contra hc₀
    let w : Fin n → Bool := fun j =>
      if j = c₀ then true
      else match st.pivots.find? (fun cp => cp.1 == j) with
        | some (_, (_, row)) => row c₀
        | none => false
    have hwc₀ : w c₀ = true := by simp [w]
    have hw_piv : ∀ cp ∈ st.pivots, w cp.1 = cp.2.2 c₀ := by
      intro cp hcp
      have hne : cp.1 ≠ c₀ := fun heq => hc₀ (heq ▸ List.mem_map.mpr ⟨cp, hcp, rfl⟩)
      have hfind : st.pivots.find? (fun cp' => cp'.1 == cp.1) = some cp := by
        cases hf : st.pivots.find? (fun cp' => cp'.1 == cp.1) with
        | none =>
          exfalso
          have := List.find?_eq_none.mp hf cp hcp
          simp at this
        | some cp' =>
          have hmem' := List.mem_of_find?_eq_some hf
          have heq1 : cp'.1 = cp.1 := by
            have := List.find?_some hf
            simpa using this
          rw [list_nodup_fst_inj hinv.pivots_nodup hmem' hcp heq1]
      simp [w, hne, hfind]
    have hw_not_piv : ∀ j : Fin n, j ≠ c₀ → j ∉ st.pivots.map Prod.fst → w j = false := by
      intro j hj_ne hj_not
      have hfind : st.pivots.find? (fun cp' => cp'.1 == j) = none := by
        rw [List.find?_eq_none]
        intro cp hcp
        simp only [beq_iff_eq]
        intro heq
        exact hj_not (heq ▸ List.mem_map.mpr ⟨cp, hcp, rfl⟩)
      simp [w, hj_ne, hfind]
    have hw_orth_piv : ∀ cp ∈ st.pivots, cp.2.2 ⬝ᵥ w = false := by
      intro cp hcp
      have hcp_ne : cp.1 ≠ c₀ := fun heq => hc₀ (heq ▸ List.mem_map.mpr ⟨cp, hcp, rfl⟩)
      rw [dotProduct]
      have hrest : ∀ j ∈ Finset.univ, j ≠ cp.1 → j ≠ c₀ → cp.2.2 j * w j = false := by
        intro j _ hj1 hj2
        by_cases hjp : j ∈ st.pivots.map Prod.fst
        · rcases List.mem_map.mp hjp with ⟨cp2, hcp2, rfl⟩
          have h0 := hinv.pivot_off cp hcp cp2 hcp2 (Ne.symm hj1)
          change (cp.2.2 cp2.1 && w cp2.1) = false
          rw [h0, Bool.false_and]
        · have h0 := hw_not_piv j hj2 hjp
          change (cp.2.2 j && w j) = false
          rw [h0, Bool.and_false]
      have hsum :
          ∑ j : Fin n, cp.2.2 j * w j = cp.2.2 cp.1 * w cp.1 + cp.2.2 c₀ * w c₀ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cp.1)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hcp_ne, Finset.mem_univ c₀⟩)]
        have hzero : ∑ j ∈ (Finset.univ.erase cp.1).erase c₀, cp.2.2 j * w j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj2 : j ≠ c₀ := (Finset.mem_erase.mp hj).1
          have hj1 : j ≠ cp.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          exact hrest j (Finset.mem_univ j) hj1 hj2
        rw [hzero, add_zero]
      rw [hsum]
      change xor (cp.2.2 cp.1 && w cp.1) (cp.2.2 c₀ && w c₀) = false
      rw [hinv.pivot_diag cp hcp, hw_piv cp hcp, hwc₀, Bool.true_and, Bool.and_true, Bool.xor_self]
    have hw_orth_rem : ∀ e ∈ st.rem, e.2 ⬝ᵥ w = false := by
      intro e he
      rw [dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      change (e.2 j && w j) = false
      rw [hinv.rem_zero e he j (hall_done j), Bool.false_and]
    have hw0 : w = 0 := hker w ((hinv.ker_iff w).mpr ⟨hw_orth_piv, hw_orth_rem⟩)
    have hfalse : w c₀ = false := by rw [hw0]; rfl
    rw [hwc₀] at hfalse
    cases hfalse
  have hlen_piv : st.pivots.length = n := by
    have hcard : (st.pivots.map Prod.fst).toFinset = Finset.univ := by
      ext c
      simp [hall_piv c]
    have h1 := List.toFinset_card_of_nodup hinv.pivots_nodup
    rw [hcard, Finset.card_univ, Fintype.card_fin, List.length_map] at h1
    exact h1.symm
  unfold solveLinearSystemF2
  simp only [st, hlen_piv, ↓reduceIte, Option.some.injEq]
  funext c
  rcases List.mem_map.mp (hall_piv c) with ⟨cp, hcp, hcp1⟩
  have hfind : st.pivots.find? (fun cp' => cp'.1 == c) = some cp := by
    cases hf : st.pivots.find? (fun cp' => cp'.1 == c) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf cp hcp
      simp [hcp1] at this
    | some cp' =>
      have hmem' := List.mem_of_find?_eq_some hf
      have heq1 : cp'.1 = cp.1 := by
        have := List.find?_some hf
        simp only [beq_iff_eq] at this
        exact this.trans hcp1.symm
      rw [list_nodup_fst_inj hinv.pivots_nodup hmem' hcp heq1]
  unfold lookupPivot
  rw [hfind]
  have hcp_sol : cp.2.2 ⬝ᵥ x = cp.2.1 := (hinv.sol_pres x hsol).1 cp hcp
  have hrow_single : cp.2.2 ⬝ᵥ x = x c := by
    rw [dotProduct, Finset.sum_eq_single c]
    · change (cp.2.2 c && x c) = x c
      rw [← hcp1, hinv.pivot_diag cp hcp, Bool.true_and]
    · intro j _ hj
      rcases List.mem_map.mp (hall_piv j) with ⟨cp2, hcp2, hcp21⟩
      have hne : cp.1 ≠ cp2.1 := by rw [hcp1, hcp21]; exact Ne.symm hj
      have h0 := hinv.pivot_off cp hcp cp2 hcp2 hne
      rw [hcp21] at h0
      change (cp.2.2 j && x j) = false
      rw [h0, Bool.false_and]
    · intro h; exact (h (Finset.mem_univ c)).elim
  exact hcp_sol.symm.trans hrow_single

/-! ### $T$-sample measurement distribution and union bound (`main.tex:272-283`) -/

/-- Exact $T$-sample product probability distribution for $T$ independent $X$-basis measurements
of $\rho_{\mathrm{out}}$. -/
noncomputable def searchSampleProb {n T : ℕ} (x : Fin n → Bool)
    (s : Fin T → Bool × (Fin n → Bool)) : ℝ :=
  ∏ t : Fin T, searchOutcomeProb x (s t)

theorem searchSampleProb_nonneg {n T : ℕ} (x : Fin n → Bool)
    (s : Fin T → Bool × (Fin n → Bool)) :
    0 ≤ searchSampleProb x s :=
  Finset.prod_nonneg fun t _ => searchOutcomeProb_nonneg x (s t)

theorem sum_searchSampleProb_eq_one {n T : ℕ} (x : Fin n → Bool) :
    ∑ s : Fin T → Bool × (Fin n → Bool), searchSampleProb x s = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin T) (β : Bool × (Fin n → Bool)) =>
    searchOutcomeProb x β)
  simp_rw [searchSampleProb]
  rw [← h]
  simp only [sum_searchOutcomeProb_eq_one, Finset.prod_const_one]

/-- Classical post-processing of $T$ $X$-basis measurement samples (`main.tex:272-280`):
discard all $\bar{\beta} = 0$ outcomes (which come from $\rho_I$) and solve the resulting
$\mathbb{F}_2$ linear system via `solveLinearSystemF2`. -/
def pauliSearchPostProcess {n T : ℕ} (s : Fin T → Bool × (Fin n → Bool)) :
    Option (Fin n → Bool) :=
  solveLinearSystemF2 (((List.finRange T).map s).filter fun β => decide (β.2 ≠ 0))

/-- Explicit classical bit-operation count of `pauliSearchPostProcess` (filtering $T$ samples of
length $n$ plus Gauss–Jordan elimination). -/
def pauliSearchBitOps {n T : ℕ} (s : Fin T → Bool × (Fin n → Bool)) : ℕ :=
  T * n + solveLinearSystemF2Ops (((List.finRange T).map s).filter fun β => decide (β.2 ≠ 0))

theorem pauliSearchBitOps_le {n T : ℕ} (s : Fin T → Bool × (Fin n → Bool)) :
    pauliSearchBitOps s ≤ T * (n * n + 4 * n) + n * n := by
  unfold pauliSearchBitOps
  have hlen : (((List.finRange T).map s).filter fun β => decide (β.2 ≠ 0)).length ≤ T := by
    calc
      (((List.finRange T).map s).filter fun β => decide (β.2 ≠ 0)).length
        ≤ ((List.finRange T).map s).length := List.length_filter_le _ _
      _ = T := by simp
  have h1 := solveLinearSystemF2Ops_le
    (((List.finRange T).map s).filter fun β => decide (β.2 ≠ 0))
  nlinarith

private theorem pauliSearchPostProcess_eq_some_of_good {n T : ℕ} (x : Fin n → Bool)
    (s : Fin T → Bool × (Fin n → Bool))
    (hcons : ∀ t : Fin T, (s t).2 ≠ 0 → (s t).2 ⬝ᵥ x = (s t).1)
    (hker : ∀ w : Fin n → Bool, (∀ t : Fin T, (s t).2 ⬝ᵥ w = false) → w = 0) :
    pauliSearchPostProcess s = some x := by
  unfold pauliSearchPostProcess
  refine solveLinearSystemF2_eq_some_of_trivial_kernel ?_ ?_
  · intro e he
    rw [List.mem_filter] at he
    rcases List.mem_map.mp he.1 with ⟨t, _, rfl⟩
    exact hcons t (of_decide_eq_true he.2)
  · intro w hw
    refine hker w fun t => ?_
    by_cases h0 : (s t).2 = 0
    · rw [h0, zero_dotProduct]; rfl
    · exact hw (s t) (List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩, decide_eq_true h0⟩)

/-- **Exact union bound on failure probability**: across $T$ independent $X$-basis measurements of
$\rho_{\mathrm{out}}$, the probability that `pauliSearchPostProcess` fails to recover $x$ is at
most $(2^n - 1)(3/4)^T$. -/
theorem sum_searchSampleProb_fail_le {n T : ℕ} (x : Fin n → Bool) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool × (Fin n → Bool) =>
          pauliSearchPostProcess s ≠ some x),
        searchSampleProb x s ≤
      ((2 ^ n - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ T := by
  let failSet := Finset.univ.filter fun s : Fin T → Bool × (Fin n → Bool) =>
    pauliSearchPostProcess s ≠ some x
  let orthSet (w : Fin n → Bool) := Finset.univ.filter fun s : Fin T → Bool × (Fin n → Bool) =>
    ∀ t : Fin T, (s t).2 ⬝ᵥ w = false
  let nonZero := Finset.univ.filter fun w : Fin n → Bool => w ≠ 0
  have hpoint (s : Fin T → Bool × (Fin n → Bool)) :
      (if s ∈ failSet then searchSampleProb x s else 0) ≤
        ∑ w ∈ nonZero, (if s ∈ orthSet w then searchSampleProb x s else 0) := by
    by_cases hsf : s ∈ failSet
    · simp only [hsf, ↓reduceIte]
      by_cases hcons : ∀ t : Fin T, (s t).2 ≠ 0 → (s t).2 ⬝ᵥ x = (s t).1
      · have hex : ∃ w ∈ nonZero, s ∈ orthSet w := by
          by_contra hno
          push Not at hno
          have hker : ∀ w : Fin n → Bool, (∀ t : Fin T, (s t).2 ⬝ᵥ w = false) → w = 0 := by
            intro w hw
            by_contra hw0
            have hmem : w ∈ nonZero := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw0⟩
            exact hno w hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hw⟩)
          have hok := pauliSearchPostProcess_eq_some_of_good x s hcons hker
          exact (Finset.mem_filter.mp hsf).2 hok
        rcases hex with ⟨w₀, hw₀, hs₀⟩
        calc
          searchSampleProb x s
            = if s ∈ orthSet w₀ then searchSampleProb x s else 0 := by simp [hs₀]
          _ ≤ ∑ w ∈ nonZero, (if s ∈ orthSet w then searchSampleProb x s else 0) :=
              Finset.single_le_sum
                (f := fun w => if s ∈ orthSet w then searchSampleProb x s else 0)
                (fun w _ => by
                  split_ifs
                  · exact searchSampleProb_nonneg x s
                  · exact le_refl 0) hw₀
      · push Not at hcons
        rcases hcons with ⟨t₀, ht₀_ne, ht₀_bad⟩
        have hpar : ((s t₀).1 ^^ (x ⬝ᵥ (s t₀).2)) = true := by
          rw [dotProduct_comm x (s t₀).2]
          cases h1 : (s t₀).1 <;> cases h2 : (s t₀).2 ⬝ᵥ x <;> simp_all
        have hzero : searchSampleProb x s = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t₀)
            (searchOutcomeProb_eq_zero_of_parity_true x ht₀_ne hpar)
        rw [hzero]
        refine Finset.sum_nonneg fun w _ => ?_
        split_ifs <;> exact le_refl 0
    · simp only [hsf, ↓reduceIte]
      refine Finset.sum_nonneg fun w _ => ?_
      split_ifs
      · exact searchSampleProb_nonneg x s
      · exact le_refl 0
  have horth_val (w : Fin n → Bool) (hw : w ≠ 0) :
      ∑ s ∈ orthSet w, searchSampleProb x s = (3 / 4 : ℝ) ^ T := by
    have hrew :
        ∑ s ∈ orthSet w, searchSampleProb x s =
          ∑ s : Fin T → Bool × (Fin n → Bool),
            ∏ t : Fin T, (if (s t).2 ⬝ᵥ w = false then searchOutcomeProb x (s t) else 0) := by
      dsimp only [orthSet]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : ∀ t : Fin T, (s t).2 ⬝ᵥ w = false
      · simp only [h, implies_true, ↓reduceIte, searchSampleProb]
      · simp only [h, ↓reduceIte]
        push Not at h
        rcases h with ⟨t₀, ht₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])).symm
    have hprod := Fintype.prod_sum (fun (_ : Fin T) (β : Bool × (Fin n → Bool)) =>
      if β.2 ⬝ᵥ w = false then searchOutcomeProb x β else 0)
    rw [hrew, ← hprod]
    have hinner :
        ∑ β : Bool × (Fin n → Bool),
            (if β.2 ⬝ᵥ w = false then searchOutcomeProb x β else 0) = 3 / 4 := by
      rw [← Finset.sum_filter]
      exact sum_searchOutcomeProb_orth_eq x hw
    simp only [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : nonZero.card = 2 ^ n - 1 := by
    have h1 : nonZero = Finset.univ.erase (0 : Fin n → Bool) := by
      ext w; simp [nonZero]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  calc
    ∑ s ∈ failSet, searchSampleProb x s
      = ∑ s : Fin T → Bool × (Fin n → Bool),
          if s ∈ failSet then searchSampleProb x s else 0 := by
        dsimp only [failSet]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ => by simp
    _ ≤ ∑ s : Fin T → Bool × (Fin n → Bool),
          ∑ w ∈ nonZero, (if s ∈ orthSet w then searchSampleProb x s else 0) :=
        Finset.sum_le_sum fun s _ => hpoint s
    _ = ∑ w ∈ nonZero,
          ∑ s : Fin T → Bool × (Fin n → Bool),
            if s ∈ orthSet w then searchSampleProb x s else 0 := Finset.sum_comm
    _ = ∑ w ∈ nonZero, ∑ s ∈ orthSet w, searchSampleProb x s := by
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp only [orthSet]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ => by simp
    _ = ∑ w ∈ nonZero, (3 / 4 : ℝ) ^ T := by
        refine Finset.sum_congr rfl fun w hw => horth_val w (Finset.mem_filter.mp hw).2
    _ = ((2 ^ n - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ T := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- Complementary success-probability lower bound:
$\Pr[\mathrm{pauliSearchPostProcess}(s) = \mathrm{some}\,x] \ge 1 - (2^n - 1)(3/4)^T$. -/
theorem sum_searchSampleProb_succ_ge {n T : ℕ} (x : Fin n → Bool) :
    1 - ((2 ^ n - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ T ≤
      ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool × (Fin n → Bool) =>
            pauliSearchPostProcess s = some x),
          searchSampleProb x s := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun s : Fin T → Bool × (Fin n → Bool) => pauliSearchPostProcess s = some x)
    (f := searchSampleProb x)
  rw [sum_searchSampleProb_eq_one] at hsplit
  have hfail := sum_searchSampleProb_fail_le (T := T) x
  linarith

/-! ### Theorem 3: Searching by Pauli searching oracle (`main.tex:281-283`) -/

/-- Query count $T(n) = 3n + 4$ achieving success probability $> 2/3$ in Theorem 3. -/
def pauliSearchQueryCount (n : ℕ) : ℕ := 3 * n + 4

theorem pauliSearchQueryCount_eq (n : ℕ) : pauliSearchQueryCount n = 3 * n + 4 := by rfl

/-- High-confidence query count $T(n, \delta) = 3n + 4\lceil \log_2(1/\delta)\rceil$ achieving
success probability $\ge 1 - \delta$. -/
noncomputable def pauliSearchQueryCountDelta (n : ℕ) (δ : ℝ) : ℕ :=
  3 * n + 4 * Nat.ceil (Real.logb 2 δ⁻¹)

/-- **Theorem 3** (*Searching by Pauli searching oracle*, `main.tex:281-283`):
for any $n$-bit searching problem with unique target $x \in \{0, 1\}^n$ and any quantum channel
$\mathcal{C}_{\mathrm{search}}$ satisfying the $\eta = 1/3$ Pauli searching oracle condition
(Eq. `\label{pso}`) whose controlled output $\mathrm{Tr}_{\mathrm{anc}}(c\text{-}
\mathcal{C}_{\mathrm{search}}[\rho_{\mathrm{in}}])$ equals $\rho_{\mathrm{out}}$ of
Eq. `\label{oott}` (realized unconditionally by `pauliSearchOracle x`):
1. Preparing $\rho_{\mathrm{in}}$, querying $c\text{-}\mathcal{C}_{\mathrm{search}}$
   $T = 3n + 4$ times ($\mathcal{O}(n)$ queries), measuring each copy in the $X$-basis
   (`xBasisPOVM n`), and running `pauliSearchPostProcess` recovers the unique target $x$ with
   probability strictly greater than $2 / 3$.
2. Every execution of the classical post-processing algorithm uses at most
   $(3n + 4)(n^2 + 4n) + n^2$ bit operations ($\mathcal{O}(n^3) = \mathcal{O}(\mathrm{poly}(n))$).
-/
theorem theorem_pauli_search {n : ℕ} (x : Fin n → Bool)
    (C : BlockDiagChannel (Fin n → Bool))
    (hOracle : IsPauliSearchOracle C x (1 / 3 : ℝ))
    (hDiag0 : upperLeftBlock
      (partialTraceLeft (controlledChannelApply C (searchRhoIn (1 / 3 : ℝ) n))) =
      searchRhoOutDiag n)
    (hDiag1 : lowerRightBlock
      (partialTraceLeft (controlledChannelApply C (searchRhoIn (1 / 3 : ℝ) n))) =
      searchRhoOutDiag n) :
    let T := pauliSearchQueryCount n
    let ρout := partialTraceLeft (controlledChannelApply C (searchRhoIn (1 / 3 : ℝ) n))
    (2 / 3 : ℝ) <
      ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool × (Fin n → Bool) =>
            pauliSearchPostProcess s = some x),
          ∏ t : Fin T, (xBasisPOVM n).densityProb ρout (s t) ∧
    ∀ s : Fin T → Bool × (Fin n → Bool),
      pauliSearchBitOps s ≤ T * (n * n + 4 * n) + n * n := by
  intro T ρout
  have hOut := partialTraceLeft_controlled_eq_searchRhoOut_of_oracle hOracle hDiag0 hDiag1
  refine ⟨?_, fun s => pauliSearchBitOps_le s⟩
  have heq :
      ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool × (Fin n → Bool) =>
            pauliSearchPostProcess s = some x),
          ∏ t : Fin T, (xBasisPOVM n).densityProb ρout (s t) =
        ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool × (Fin n → Bool) =>
              pauliSearchPostProcess s = some x),
            searchSampleProb x s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ρout, hOut, searchSampleProb, searchOutcomeProb_eq_densityProb]
  rw [heq]
  have hge := sum_searchSampleProb_succ_ge (T := T) x
  have hbound : ((2 ^ n - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ T < 1 / 3 := by
    have hnat : ((2 ^ n - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      have hle : 2 ^ n - 1 ≤ 2 ^ n := Nat.sub_le _ _
      exact_mod_cast hle
    have hpow : (2 : ℝ) ^ n * (3 / 4 : ℝ) ^ T =
        ((27 / 32 : ℝ) ^ n) * (81 / 256 : ℝ) := by
      dsimp only [T, pauliSearchQueryCount]
      rw [pow_add, pow_mul, ← mul_assoc, ← mul_pow]
      norm_num
    have h27 : (27 / 32 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hnonneg : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ T := by positivity
    calc
      ((2 ^ n - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ T
        ≤ (2 : ℝ) ^ n * (3 / 4 : ℝ) ^ T := mul_le_mul_of_nonneg_right hnat hnonneg
      _ = ((27 / 32 : ℝ) ^ n) * (81 / 256 : ℝ) := hpow
      _ ≤ 1 * (81 / 256 : ℝ) := by nlinarith
      _ < 1 / 3 := by norm_num
  linarith

/-- High-probability amplification of **Theorem 3** (`main.tex:281-283`): for any failure tolerance
$0 < \delta \le 1$, using $T = 3n + 4\lceil\log_2(1/\delta)\rceil$ queries recovers $x$ with
probability at least $1 - \delta$. -/
theorem theorem_pauli_search_high_prob {n : ℕ} (x : Fin n → Bool)
    (C : BlockDiagChannel (Fin n → Bool))
    (hOracle : IsPauliSearchOracle C x (1 / 3 : ℝ))
    (hDiag0 : upperLeftBlock
      (partialTraceLeft (controlledChannelApply C (searchRhoIn (1 / 3 : ℝ) n))) =
      searchRhoOutDiag n)
    (hDiag1 : lowerRightBlock
      (partialTraceLeft (controlledChannelApply C (searchRhoIn (1 / 3 : ℝ) n))) =
      searchRhoOutDiag n)
    {δ : ℝ} (hδ : 0 < δ) :
    let T := pauliSearchQueryCountDelta n δ
    let ρout := partialTraceLeft (controlledChannelApply C (searchRhoIn (1 / 3 : ℝ) n))
    1 - δ ≤
      ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool × (Fin n → Bool) =>
            pauliSearchPostProcess s = some x),
          ∏ t : Fin T, (xBasisPOVM n).densityProb ρout (s t) ∧
    ∀ s : Fin T → Bool × (Fin n → Bool),
      pauliSearchBitOps s ≤ T * (n * n + 4 * n) + n * n := by
  intro T ρout
  have hOut := partialTraceLeft_controlled_eq_searchRhoOut_of_oracle hOracle hDiag0 hDiag1
  refine ⟨?_, fun s => pauliSearchBitOps_le s⟩
  have heq :
      ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool × (Fin n → Bool) =>
            pauliSearchPostProcess s = some x),
          ∏ t : Fin T, (xBasisPOVM n).densityProb ρout (s t) =
        ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool × (Fin n → Bool) =>
              pauliSearchPostProcess s = some x),
            searchSampleProb x s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ρout, hOut, searchSampleProb, searchOutcomeProb_eq_densityProb]
  rw [heq]
  have hge := sum_searchSampleProb_succ_ge (T := T) x
  set k := Nat.ceil (Real.logb 2 δ⁻¹)
  have hnat : ((2 ^ n - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    have hle : 2 ^ n - 1 ≤ 2 ^ n := Nat.sub_le _ _
    exact_mod_cast hle
  have h27 : (2 : ℝ) ^ n * (3 / 4 : ℝ) ^ (3 * n) ≤ 1 := by
    rw [pow_mul, ← mul_pow]
    have : (2 : ℝ) * (3 / 4 : ℝ) ^ 3 = 27 / 32 := by norm_num
    rw [this]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have h4k : (3 / 4 : ℝ) ^ (4 * k) ≤ δ := by
    have h1 : (3 / 4 : ℝ) ^ (4 * k) ≤ (2⁻¹ : ℝ) ^ k := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) k
    have h2 : δ⁻¹ ≤ (2 : ℝ) ^ k := by
      have hceil : Real.logb 2 δ⁻¹ ≤ (k : ℝ) := Nat.le_ceil _
      have hr : (2 : ℝ) ^ (Real.logb 2 δ⁻¹) ≤ (2 : ℝ) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
      rw [Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hδ), Real.rpow_natCast] at hr
      exact hr
    have h3 : (2⁻¹ : ℝ) ^ k ≤ δ := by
      rw [inv_pow]
      have hpos : (0 : ℝ) < δ⁻¹ := inv_pos.mpr hδ
      simpa using (inv_le_inv₀ (by positivity) hpos).mpr h2
    exact h1.trans h3
  have hbound : ((2 ^ n - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ T ≤ δ := by
    have hnonneg : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ T := by positivity
    calc
      ((2 ^ n - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ T
        ≤ (2 : ℝ) ^ n * (3 / 4 : ℝ) ^ T := mul_le_mul_of_nonneg_right hnat hnonneg
      _ = ((2 : ℝ) ^ n * (3 / 4 : ℝ) ^ (3 * n)) * (3 / 4 : ℝ) ^ (4 * k) := by
          dsimp only [T, pauliSearchQueryCountDelta]
          rw [pow_add, mul_assoc]
      _ ≤ 1 * δ := mul_le_mul h27 h4k (by positivity) zero_le_one
      _ = δ := one_mul δ
  linarith

/-- Unconditional instantiation of **Theorem 3** using the Appendix B oracle
`pauliSearchOracle x`. -/
theorem theorem_pauli_search_appendixB {n : ℕ} (x : Fin n → Bool) :
    let T := pauliSearchQueryCount n
    let ρout := partialTraceLeft
      (controlledChannelApply (pauliSearchOracle x) (searchRhoIn (1 / 3 : ℝ) n))
    (2 / 3 : ℝ) <
      ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool × (Fin n → Bool) =>
            pauliSearchPostProcess s = some x),
          ∏ t : Fin T, (xBasisPOVM n).densityProb ρout (s t) ∧
    ∀ s : Fin T → Bool × (Fin n → Bool),
      pauliSearchBitOps s ≤ T * (n * n + 4 * n) + n * n :=
  theorem_pauli_search x (pauliSearchOracle x) (isPauliSearchOracle_pauliSearchOracle x)
    (by rw [partialTraceLeft_controlled_pauliSearchOracle, upperLeftBlock_searchRhoOut])
    (by rw [partialTraceLeft_controlled_pauliSearchOracle, lowerRightBlock_searchRhoOut])

/-- Asymptotic $\mathcal{O}(n)$ query complexity of Theorem 3 (`main.tex:282`). -/
theorem pauliSearchQueryCount_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (pauliSearchQueryCount n : ℝ))
      (fun n : ℕ => (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨7, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  simp only [pauliSearchQueryCount]
  push_cast
  linarith

/-- Asymptotic $\mathcal{O}(n^3)$ classical time complexity of Theorem 3 (`main.tex:282`). -/
theorem pauliSearchBitOps_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ((pauliSearchQueryCount n * (n * n + 4 * n) + n * n : ℕ) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨36, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  simp only [pauliSearchQueryCount]
  push_cast
  nlinarith

end Papers.arxiv_2412_03109
