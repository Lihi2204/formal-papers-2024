module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21942.Defs
public import Papers.arxiv_2410_21942.PrefixSumset
public import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large Items via Reed-Solomon Perfect Hash Families (`lem:large-items-high-dim`, `lem:large-items`)

Formalizes:
- Deterministic Reed-Solomon polynomial perfect hash families over $\mathbb{F}_p$ (`main.tex:569`),
  proved to satisfy `Cslib.IsPerfectHashFamily` with prime size
  $p \le 2 \max(2, m^2 (\lfloor \log_2(n + 1) \rfloor + 1))$ via Bertrand's postulate.
- **Lemma 4.2 (`lem:large-items-high-dim`, `main.tex:555-573`)**: Las Vegas (and deterministic)
  high-dimensional large-items combination computing $Z' = (Z + \mathcal{S}(X_L, t)) \cap [0..t]^d$
  via `prefixSumsetLvExec` (resp. `prefixSumsetDetExec`) over all buckets of the Reed-Solomon
  family.
- **Lemma 3.1 (`lem:large-items`, `main.tex:388-399`)**: 1D specialization with $\sqrt{|X_L| + 1}$
  running-time dependence.
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise

/-! ### Index representation of `subsetSums` for lists -/

/-- A vector `s` lies in `subsetSums (L : Multiset α)` iff it is the sum of `L[j]` over some
index subset `I : Finset (Fin L.length)`. -/
theorem mem_subsetSums_list_iff {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (L : List α) (s : α) :
    s ∈ subsetSums (L : Multiset α) ↔
      ∃ I : Finset (Fin L.length), s = ∑ j ∈ I, L[j.val]'j.isLt := by
  induction L generalizing s with
  | nil =>
    simp only [Multiset.coe_nil, subsetSums_zero, Finset.mem_singleton, List.length_nil]
    constructor
    · rintro rfl; exact ⟨∅, by simp⟩
    · rintro ⟨I, rfl⟩
      have hI : I = ∅ := Finset.eq_empty_of_isEmpty I
      simp [hI]
  | cons x xs ih =>
    have hcons : ((x :: xs : List α) : Multiset α) = x ::ₘ (xs : Multiset α) := rfl
    rw [hcons, subsetSums_cons_eq_union, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hs | ⟨s', hs', rfl⟩)
      · obtain ⟨I, rfl⟩ := (ih s).1 hs
        refine ⟨I.map ⟨Fin.succ, Fin.succ_injective _⟩, ?_⟩
        rw [Finset.sum_map]
        rfl
      · obtain ⟨I, rfl⟩ := (ih s').1 hs'
        let I' : Finset (Fin (x :: xs).length) := I.map ⟨Fin.succ, Fin.succ_injective _⟩
        have h0 : (0 : Fin (x :: xs).length) ∉ I' := by
          simp [I']
        refine ⟨insert 0 I', ?_⟩
        rw [Finset.sum_insert h0, add_comm]
        congr 1
        rw [Finset.sum_map]
        rfl
    · rintro ⟨I, rfl⟩
      let I' : Finset (Fin xs.length) := Finset.univ.filter fun j ↦ j.succ ∈ I
      have hsum_tail : ∑ j ∈ I.erase 0, (x :: xs)[j.val]'j.isLt =
          ∑ j ∈ I', xs[j.val]'j.isLt := by
        have hmap : I.erase 0 = I'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext k
          simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.Embedding.coeFn_mk, I']
          constructor
          · rintro ⟨hk0, hkI⟩
            exact Fin.cases (fun h0 _ ↦ absurd rfl h0) (fun j _ hj ↦ ⟨j, hj, rfl⟩) k hk0 hkI
          · rintro ⟨j, hjI, rfl⟩
            exact ⟨Fin.succ_ne_zero j, hjI⟩
        rw [hmap, Finset.sum_map]
        rfl
      by_cases h0 : (0 : Fin (x :: xs).length) ∈ I
      · right
        refine ⟨∑ j ∈ I', xs[j.val]'j.isLt, (ih _).2 ⟨I', rfl⟩, ?_⟩
        rw [← Finset.insert_erase h0, Finset.sum_insert (Finset.notMem_erase 0 I),
          hsum_tail, add_comm]
        rfl
      · left
        rw [(ih _)]
        refine ⟨I', ?_⟩
        have her : I.erase 0 = I := Finset.erase_eq_of_notMem h0
        rw [← her, hsum_tail]

/-! ### Reed-Solomon Perfect Hash Family (`main.tex:569`) -/

/-- Polynomial degree `D = ⌊log₂(n + 1)⌋` for base-`p` encoding of indices in `Fin n`. -/
@[expose]
def rsDegree (n : ℕ) : ℕ := Nat.log 2 (n + 1)

/-- Deterministic prime `p = K` selected via Bertrand's postulate in
`(max 2 (m^2 * (D + 1)), 2 * max 2 (m^2 * (D + 1))]` (`main.tex:569`). -/
noncomputable def rsPrime (n m : ℕ) : ℕ :=
  Nat.find (Nat.exists_prime_lt_and_le_two_mul (max 2 (m * m * (rsDegree n + 1))) (by omega))

/-- `rsPrime n m` is prime. -/
theorem rsPrime_prime (n m : ℕ) : (rsPrime n m).Prime :=
  (Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul
    (max 2 (m * m * (rsDegree n + 1))) (by omega))).1

/-- Lower bound `max 2 (m^2 * (rsDegree n + 1)) < rsPrime n m`. -/
theorem rsPrime_gt (n m : ℕ) : max 2 (m * m * (rsDegree n + 1)) < rsPrime n m :=
  (Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul
    (max 2 (m * m * (rsDegree n + 1))) (by omega))).2.1

/-- Upper bound `rsPrime n m ≤ 2 * max 2 (m^2 * (rsDegree n + 1))`. -/
theorem rsPrime_le (n m : ℕ) : rsPrime n m ≤ 2 * max 2 (m * m * (rsDegree n + 1)) :=
  (Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul
    (max 2 (m * m * (rsDegree n + 1))) (by omega))).2.2

/-- `rsPrime n m` is positive (in fact `≥ 3`). -/
theorem rsPrime_pos (n m : ℕ) : 0 < rsPrime n m :=
  (rsPrime_prime n m).pos

/-- Polynomial `P_x ∈ (ZMod p)[X]` of degree at most `D` whose coefficients are the base-`p`
digits of `x` (`main.tex:569`). -/
noncomputable def rsPoly (p D x : ℕ) : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.range (D + 1),
    Polynomial.C (((x / p ^ j) % p : ℕ) : ZMod p) * Polynomial.X ^ j

private theorem rsPoly_natDegree_le (p D x : ℕ) : (rsPoly p D x).natDegree ≤ D := by
  unfold rsPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjle : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hjle

private theorem rsPoly_coeff (p D x j : ℕ) (hj : j ≤ D) :
    (rsPoly p D x).coeff j = (((x / p ^ j) % p : ℕ) : ZMod p) := by
  unfold rsPoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  have hmem : j ∈ Finset.range (D + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
  rw [Finset.sum_eq_single j]
  · simp [Polynomial.lcoeff_apply]
  · intro b _ hb
    simp [Polynomial.lcoeff_apply, hb.symm]
  · intro hnot; exact absurd hmem hnot

private theorem eq_of_base_digits_eq {p : ℕ} (hp : 1 ≤ p) :
    ∀ D x y, x < p ^ (D + 1) → y < p ^ (D + 1) →
      (∀ j ≤ D, (x / p ^ j) % p = (y / p ^ j) % p) → x = y := by
  intro D
  induction D with
  | zero =>
    intro x y hx hy hdig
    have h0 := hdig 0 le_rfl
    simp only [pow_zero, Nat.div_one] at h0
    simp only [Nat.zero_add, pow_one] at hx hy
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h0
    exact h0
  | succ D ih =>
    intro x y hx hy hdig
    have h0 : x % p = y % p := by
      have := hdig 0 (Nat.zero_le _)
      simpa using this
    have hx' : x / p < p ^ (D + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact hx
    have hy' : y / p < p ^ (D + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact hy
    have hdiv : x / p = y / p := by
      refine ih (x / p) (y / p) hx' hy' fun j hj ↦ ?_
      have hstep := hdig (j + 1) (Nat.succ_le_succ hj)
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
      exact hstep
    rw [← Nat.div_add_mod x p, ← Nat.div_add_mod y p, hdiv, h0]

private theorem rsPoly_injective {p D x y : ℕ} (hp : 2 ≤ p)
    (hx : x < p ^ (D + 1)) (hy : y < p ^ (D + 1))
    (heq : rsPoly p D x = rsPoly p D y) : x = y := by
  refine eq_of_base_digits_eq (by omega) D x y hx hy fun j hj ↦ ?_
  have hc : (rsPoly p D x).coeff j = (rsPoly p D y).coeff j := congrArg (·.coeff j) heq
  rw [rsPoly_coeff p D x j hj, rsPoly_coeff p D y j hj] at hc
  have hval := congrArg ZMod.val hc
  rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
    ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))] at hval
  exact hval

/-- The `a`-th Reed-Solomon hash function `h_a(x) = P_x(a) ∈ Fin p` (`main.tex:569`). -/
noncomputable def rsHash (p D n : ℕ) (hp : 0 < p) (a : Fin p) (x : Fin n) : Fin p :=
  have : NeZero p := ⟨hp.ne'⟩
  ⟨((rsPoly p D x.val).eval (a.val : ZMod p)).val, ZMod.val_lt _⟩

/-- The deterministic Reed-Solomon hash family `ℋ = {h_0, ..., h_{p-1}}` of functions
`Fin n → Fin (rsPrime n m)` (`main.tex:569`). -/
noncomputable def rsHashFamily (n m : ℕ) : Finset (Fin n → Fin (rsPrime n m)) :=
  Finset.univ.image (rsHash (rsPrime n m) (rsDegree n) n (rsPrime_pos n m))

/-- Every subset `S ⊆ Fin n` of size at most `m` is mapped injectively by some hash function
`rsHash (rsPrime n m) (rsDegree n) n _ a` (`main.tex:569`). -/
theorem exists_rsHash_injOn (n m : ℕ) (S : Finset (Fin n)) (hS : S.card ≤ m) :
    ∃ a : Fin (rsPrime n m),
      Set.InjOn (rsHash (rsPrime n m) (rsDegree n) n (rsPrime_pos n m) a) S := by
  set p := rsPrime n m
  set D := rsDegree n
  have hp_prime : p.Prime := rsPrime_prime n m
  have hp_pos : 0 < p := hp_prime.pos
  have hp_gt : max 2 (m * m * (D + 1)) < p := rsPrime_gt n m
  have : Fact p.Prime := ⟨hp_prime⟩
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hpow : n < p ^ (D + 1) := by
    have h1 : n + 1 < 2 ^ (D + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 1)
    have h2 : 2 ^ (D + 1) ≤ p ^ (D + 1) := Nat.pow_le_pow_left hp_prime.two_le (D + 1)
    omega
  let pairBad : Fin n × Fin n → Finset (Fin p) := fun xy ↦
    Finset.univ.filter fun a : Fin p ↦
      rsHash p D n hp_pos a xy.1 = rsHash p D n hp_pos a xy.2
  let bad : Finset (Fin p) := S.offDiag.biUnion pairBad
  have hpair_le : ∀ xy ∈ S.offDiag, (pairBad xy).card ≤ D := by
    intro xy hxy
    have hne : xy.1 ≠ xy.2 := (Finset.mem_offDiag.1 hxy).2.2
    let Q : Polynomial (ZMod p) := rsPoly p D xy.1.val - rsPoly p D xy.2.val
    have hQne : Q ≠ 0 := by
      intro h0
      have heq : rsPoly p D xy.1.val = rsPoly p D xy.2.val := sub_eq_zero.1 h0
      have hv := rsPoly_injective hp_prime.two_le (xy.1.isLt.trans hpow) (xy.2.isLt.trans hpow) heq
      exact hne (Fin.ext hv)
    have hQdeg : Q.natDegree ≤ D :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (rsPoly_natDegree_le p D xy.1.val) (rsPoly_natDegree_le p D xy.2.val))
    have himg : (pairBad xy).image (fun a : Fin p ↦ (a.val : ZMod p)) ⊆ Q.roots.toFinset := by
      intro r hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
      have hheq : rsHash p D n hp_pos a xy.1 = rsHash p D n hp_pos a xy.2 :=
        (Finset.mem_filter.1 ha).2
      have hveq : ((rsPoly p D xy.1.val).eval (a.val : ZMod p)).val =
          ((rsPoly p D xy.2.val).eval (a.val : ZMod p)).val := congrArg Fin.val hheq
      have heval : (rsPoly p D xy.1.val).eval (a.val : ZMod p) =
          (rsPoly p D xy.2.val).eval (a.val : ZMod p) := ZMod.val_injective p hveq
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, heval, sub_self]
    have hinj : Function.Injective (fun a : Fin p ↦ (a.val : ZMod p)) := by
      intro a b hab
      have hval := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hval
      exact Fin.ext hval
    calc
      (pairBad xy).card = ((pairBad xy).image (fun a : Fin p ↦ (a.val : ZMod p))).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card himg
      _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ D := hQdeg
  have hbad_lt : bad.card < (Finset.univ : Finset (Fin p)).card := by
    have h1 : bad.card ≤ ∑ xy ∈ S.offDiag, (pairBad xy).card := Finset.card_biUnion_le
    have h2 : ∑ xy ∈ S.offDiag, (pairBad xy).card ≤ S.offDiag.card * D := by
      calc
        ∑ xy ∈ S.offDiag, (pairBad xy).card ≤ ∑ _ ∈ S.offDiag, D := Finset.sum_le_sum hpair_le
        _ = S.offDiag.card * D := by simp
    have h3 : S.offDiag.card ≤ m * m := by
      rw [Finset.offDiag_card]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hS hS)
    have h4 : S.offDiag.card * D ≤ m * m * D := Nat.mul_le_mul_right D h3
    have h5 : m * m * D ≤ m * m * (D + 1) := Nat.mul_le_mul_left _ (Nat.le_succ D)
    have h6 : m * m * (D + 1) ≤ max 2 (m * m * (D + 1)) := le_max_right _ _
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, _, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨a, fun x hx y hy hxy ↦ ?_⟩
  by_contra hne
  apply ha_not
  refine Finset.mem_biUnion.2 ⟨(x, y), Finset.mem_offDiag.2 ⟨hx, hy, hne⟩, ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ a, hxy⟩

/-- `rsHashFamily n m` is a `Cslib.IsPerfectHashFamily` for every `s ≤ m` (`main.tex:569`). -/
theorem rsHashFamily_isPerfectHashFamily (n m s : ℕ) (hs : s ≤ m) :
    Cslib.IsPerfectHashFamily (rsHashFamily n m) s := by
  intro S hS
  obtain ⟨a, ha⟩ := exists_rsHash_injOn n m S (hS ▸ hs)
  exact ⟨rsHash (rsPrime n m) (rsDegree n) n (rsPrime_pos n m) a,
    Finset.mem_image_of_mem _ (Finset.mem_univ a), ha⟩

/-! ### Large-item cardinality bound (`main.tex:567`) -/

/-- Any subset of large items `X_L` (each having a positive coordinate at least `γ t`) whose sum
plus `z` stays inside `[0 .. t]^d` has cardinality at most `⌈d / γ⌉` (`main.tex:567`). -/
theorem largeItems_subset_card_le {d t : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {X_L : List (Fin d → ℕ)}
    (hXL : ∀ x ∈ X_L, ∃ i : Fin d, γ * (t : ℝ) ≤ (x i : ℝ) ∧ 0 < x i)
    {z : Fin d → ℕ} {I : Finset (Fin X_L.length)}
    (hsum : z + ∑ j ∈ I, X_L[j.val]'j.isLt ∈ box d t) :
    I.card ≤ ⌈(d : ℝ) / γ⌉₊ := by
  by_cases ht : t = 0
  · subst ht
    have hI0 : I = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.2 fun j hj ↦ ?_
      obtain ⟨i, _, hpos⟩ := hXL (X_L[j.val]'j.isLt) (List.getElem_mem j.isLt)
      have hle := mem_box_iff.1 hsum i
      simp only [Pi.add_apply, Finset.sum_apply] at hle
      have hjle : (X_L[j.val]'j.isLt) i ≤ ∑ k ∈ I, (X_L[k.val]'k.isLt) i :=
        Finset.single_le_sum (f := fun k : Fin X_L.length ↦ (X_L[k.val]'k.isLt) i)
          (fun _ _ ↦ Nat.zero_le _) hj
      omega
    rw [hI0, Finset.card_empty]
    exact Nat.zero_le _
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero ht)
    have hcoord : ∀ i : Fin d, ∑ j ∈ I, ((X_L[j.val]'j.isLt) i : ℝ) ≤ (t : ℝ) := by
      intro i
      have hle := mem_box_iff.1 hsum i
      simp only [Pi.add_apply, Finset.sum_apply] at hle
      have hnat : ∑ j ∈ I, (X_L[j.val]'j.isLt) i ≤ t := (Nat.le_add_left _ _).trans hle
      exact_mod_cast hnat
    have hitem : ∀ j ∈ I, γ * (t : ℝ) ≤ ∑ i : Fin d, ((X_L[j.val]'j.isLt) i : ℝ) := by
      intro j _
      obtain ⟨i, hi, _⟩ := hXL (X_L[j.val]'j.isLt) (List.getElem_mem j.isLt)
      exact hi.trans (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i))
    have hdouble : (I.card : ℝ) * (γ * (t : ℝ)) ≤ (d : ℝ) * (t : ℝ) := by
      calc
        (I.card : ℝ) * (γ * (t : ℝ)) = ∑ _ ∈ I, (γ * (t : ℝ)) := by simp
        _ ≤ ∑ j ∈ I, ∑ i : Fin d, ((X_L[j.val]'j.isLt) i : ℝ) := Finset.sum_le_sum hitem
        _ = ∑ i : Fin d, ∑ j ∈ I, ((X_L[j.val]'j.isLt) i : ℝ) := Finset.sum_comm
        _ ≤ ∑ _ : Fin d, (t : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (d : ℝ) * (t : ℝ) := by simp
    have hdiv : (I.card : ℝ) ≤ (d : ℝ) / γ := by
      rw [le_div_iff₀ hγ]
      exact le_of_mul_le_mul_right (by linarith : (I.card : ℝ) * γ * (t : ℝ) ≤ (d : ℝ) * (t : ℝ))
        ht_pos
    exact Nat.le_ceil _ |> fun h ↦ by exact_mod_cast hdiv.trans h

/-! ### Bucketed prefix-sumset combination over `rsHashFamily` -/

/-- Bucket of items in `X_L` hashed to `k : Fin p` under `h : Fin X_L.length → Fin p`. -/
def hashBucket {d p : ℕ} (X_L : List (Fin d → ℕ)) (h : Fin X_L.length → Fin p) (k : Fin p) :
    Finset (Fin d → ℕ) :=
  (Finset.univ.filter fun j : Fin X_L.length ↦ h j = k).image fun j ↦ X_L[j.val]'j.isLt

private theorem sum_card_hashBucket_le {d p : ℕ} (X_L : List (Fin d → ℕ))
    (h : Fin X_L.length → Fin p) :
    ∑ k : Fin p, (hashBucket X_L h k).card ≤ X_L.length := by
  calc
    ∑ k : Fin p, (hashBucket X_L h k).card
      ≤ ∑ k : Fin p, (Finset.univ.filter fun j : Fin X_L.length ↦ h j = k).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = (Finset.univ : Finset (Fin X_L.length)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext j; simp
        · intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro j h1 h2
          exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    _ = X_L.length := by simp

/-- Generic large-items combination over the Reed-Solomon hash family using any exact
prefix-restricted sumset solver `solve` (`main.tex:561-566`). -/
noncomputable def largeItemsHashRun {d : ℕ}
    (solve : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → Option (Finset (Fin d → ℕ)) × ℝ)
    (γ : ℝ) (X_L : List (Fin d → ℕ)) (Z : Finset (Fin d → ℕ)) (t : ℕ) :
    Finset (Fin d → ℕ) × ℝ :=
  let m := ⌈(d : ℝ) / γ⌉₊
  let n := X_L.length
  let D := rsDegree n
  let p := rsPrime n m
  let hp := rsPrime_pos n m
  let hashBuildCost : ℝ := ((p * (n * (D + 1) + p) : ℕ) : ℝ)
  let perHash : Fin p → Finset (Fin d → ℕ) × ℝ := fun a ↦
    let h := rsHash p D n hp a
    (List.finRange p).foldl (fun accCost k ↦
      let Bk := insert (0 : Fin d → ℕ) (hashBucket X_L h k)
      let r := solve accCost.1 Bk t
      (r.1.getD ∅, accCost.2 + r.2)) (Z, 0)
  (List.finRange p).foldl (fun accCost a ↦
    let r := perHash a
    (accCost.1 ∪ r.1, accCost.2 + r.2 + ((r.1.card + 1 : ℕ) : ℝ))) (∅, hashBuildCost)

private theorem foldl_bucket_fst_subset {d p : ℕ}
    {solve : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → Option (Finset (Fin d → ℕ)) × ℝ}
    {t : ℕ} (hsolve : ∀ A B, (solve A B t).1 = some ((A + B) ∩ box d t))
    (X_L : List (Fin d → ℕ)) (h : Fin X_L.length → Fin p)
    (Z : Finset (Fin d → ℕ)) (_hZ : Z ⊆ box d t) :
    ∀ (ks : List (Fin p)) (acc : Finset (Fin d → ℕ)) (c₀ : ℝ),
      ks.Nodup →
      (∀ z ∈ acc, ∃ z₀ ∈ Z, ∃ I : Finset (Fin X_L.length),
        (∀ j ∈ I, h j ∉ ks) ∧ z = z₀ + ∑ j ∈ I, X_L[j.val]'j.isLt) →
      acc ⊆ box d t →
      let out := (ks.foldl (fun accCost k ↦
        let Bk := insert (0 : Fin d → ℕ) (hashBucket X_L h k)
        let r := solve accCost.1 Bk t
        (r.1.getD ∅, accCost.2 + r.2)) (acc, c₀)).1
      out ⊆ (Z + subsetSumsUpTo d (X_L : Multiset (Fin d → ℕ)) t) ∩ box d t := by
  intro ks
  induction ks with
  | nil =>
    intro acc c₀ _ hacc hbox
    dsimp only
    intro z hz
    obtain ⟨z₀, hz₀, I, _, rfl⟩ := hacc z hz
    have hzbox : z₀ + ∑ j ∈ I, X_L[j.val]'j.isLt ∈ box d t := hbox hz
    refine Finset.mem_inter.2 ⟨Finset.add_mem_add hz₀ ?_, hzbox⟩
    refine mem_subsetSumsUpTo_iff.2 ⟨(mem_subsetSums_list_iff X_L _).2 ⟨I, rfl⟩, ?_⟩
    exact fun i ↦ (Nat.le_add_left _ _).trans (mem_box_iff.1 hzbox i)
  | cons k ks ih =>
    intro acc c₀ hnod hacc hbox
    dsimp only
    rw [List.foldl_cons]
    dsimp only
    rw [hsolve, Option.getD_some]
    obtain ⟨hk_not, hnod'⟩ := List.nodup_cons.1 hnod
    refine ih _ _ hnod' ?_ Finset.inter_subset_right
    intro z hz
    obtain ⟨hadd, _⟩ := Finset.mem_inter.1 hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hadd
    obtain ⟨z₀, hz₀, I, hI, rfl⟩ := hacc a ha
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · refine ⟨z₀, hz₀, I, fun j hj hmem ↦ hI j hj (List.mem_cons_of_mem k hmem), ?_⟩
      simp
    · obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.1 hb'
      have hj₀k : h j₀ = k := (Finset.mem_filter.1 hj₀).2
      have hj₀_not : j₀ ∉ I := fun hmem ↦ hI j₀ hmem (by rw [hj₀k]; exact List.mem_cons_self ..)
      refine ⟨z₀, hz₀, insert j₀ I, fun j hj hmem ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hj with rfl | hjI
        · rw [hj₀k] at hmem; exact hk_not hmem
        · exact hI j hjI (List.mem_cons_of_mem k hmem)
      · rw [Finset.sum_insert hj₀_not]; abel

private theorem foldl_bucket_mem_of_inj {d p : ℕ}
    {solve : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → Option (Finset (Fin d → ℕ)) × ℝ}
    {t : ℕ} (hsolve : ∀ A B, (solve A B t).1 = some ((A + B) ∩ box d t))
    (X_L : List (Fin d → ℕ)) (h : Fin X_L.length → Fin p)
    {I : Finset (Fin X_L.length)} (hinj : Set.InjOn h I)
    (z₀ : Fin d → ℕ) (htot : z₀ + ∑ j ∈ I, X_L[j.val]'j.isLt ∈ box d t) :
    ∀ (ks : List (Fin p)) (acc : Finset (Fin d → ℕ)) (c₀ : ℝ) (J : Finset (Fin X_L.length)),
      ks.Nodup →
      J ⊆ I →
      (∀ j ∈ J, h j ∉ ks) →
      z₀ + ∑ j ∈ J, X_L[j.val]'j.isLt ∈ acc →
      z₀ + ∑ j ∈ I.filter (fun j ↦ j ∈ J ∨ h j ∈ ks), X_L[j.val]'j.isLt ∈
        (ks.foldl (fun accCost k ↦
          let Bk := insert (0 : Fin d → ℕ) (hashBucket X_L h k)
          let r := solve accCost.1 Bk t
          (r.1.getD ∅, accCost.2 + r.2)) (acc, c₀)).1 := by
  intro ks
  induction ks with
  | nil =>
    intro acc c₀ J _ hJI _ hmem
    have hfilt : I.filter (fun j ↦ j ∈ J ∨ h j ∈ ([] : List (Fin p))) = J := by
      ext j; simp only [Finset.mem_filter, List.not_mem_nil, or_false]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hJI h, h⟩⟩
    rw [hfilt]; exact hmem
  | cons k ks ih =>
    intro acc c₀ J hnod hJI hJnot hmem
    obtain ⟨hk_not, hnod'⟩ := List.nodup_cons.1 hnod
    rw [List.foldl_cons]
    dsimp only
    rw [hsolve, Option.getD_some]
    by_cases hex : ∃ j₀ ∈ I, h j₀ = k
    · obtain ⟨j₀, hj₀I, hj₀k⟩ := hex
      have hj₀_notJ : j₀ ∉ J := fun hmemJ ↦
        hJnot j₀ hmemJ (by rw [hj₀k]; exact List.mem_cons_self ..)
      have hJ'sub : insert j₀ J ⊆ I := Finset.insert_subset hj₀I hJI
      have hJ'not : ∀ j ∈ insert j₀ J, h j ∉ ks := by
        intro j hj hmemks
        rcases Finset.mem_insert.1 hj with rfl | hjJ
        · rw [hj₀k] at hmemks; exact hk_not hmemks
        · exact hJnot j hjJ (List.mem_cons_of_mem k hmemks)
      have hbox' : z₀ + ∑ j ∈ insert j₀ J, X_L[j.val]'j.isLt ∈ box d t := by
        refine mem_box_iff.2 fun r ↦ ?_
        have htot_r := mem_box_iff.1 htot r
        simp only [Pi.add_apply, Finset.sum_apply] at htot_r ⊢
        have hsub_le : ∑ j ∈ insert j₀ J, (X_L[j.val]'j.isLt) r ≤
            ∑ j ∈ I, (X_L[j.val]'j.isLt) r :=
          Finset.sum_le_sum_of_subset hJ'sub
        omega
      have hstep_mem : z₀ + ∑ j ∈ insert j₀ J, X_L[j.val]'j.isLt ∈
          (acc + insert 0 (hashBucket X_L h k)) ∩ box d t := by
        refine Finset.mem_inter.2 ⟨?_, hbox'⟩
        have hbmem : X_L[j₀.val]'j₀.isLt ∈ insert 0 (hashBucket X_L h k) :=
          Finset.mem_insert_of_mem (Finset.mem_image.2
            ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj₀k⟩, rfl⟩)
        have heq : z₀ + ∑ j ∈ insert j₀ J, X_L[j.val]'j.isLt =
            (z₀ + ∑ j ∈ J, X_L[j.val]'j.isLt) + X_L[j₀.val]'j₀.isLt := by
          rw [Finset.sum_insert hj₀_notJ]; abel
        rw [heq]
        exact Finset.add_mem_add hmem hbmem
      have hrec := ih ((acc + insert 0 (hashBucket X_L h k)) ∩ box d t)
        (c₀ + (solve acc (insert 0 (hashBucket X_L h k)) t).2)
        (insert j₀ J) hnod' hJ'sub hJ'not hstep_mem
      have hfilt_eq : I.filter (fun j ↦ j ∈ J ∨ h j ∈ k :: ks) =
          I.filter (fun j ↦ j ∈ insert j₀ J ∨ h j ∈ ks) := by
        ext j
        simp only [Finset.mem_filter, List.mem_cons, Finset.mem_insert]
        constructor
        · rintro ⟨hjI, hjJ | hjk | hjks⟩
          · exact ⟨hjI, Or.inl (Or.inr hjJ)⟩
          · exact ⟨hjI, Or.inl (Or.inl (hinj hjI hj₀I (hjk.trans hj₀k.symm)))⟩
          · exact ⟨hjI, Or.inr hjks⟩
        · rintro ⟨hjI, (rfl | hjJ) | hjks⟩
          · exact ⟨hjI, Or.inr (Or.inl hj₀k)⟩
          · exact ⟨hjI, Or.inl hjJ⟩
          · exact ⟨hjI, Or.inr (Or.inr hjks)⟩
      rwa [hfilt_eq]
    · push Not at hex
      have hbox' : z₀ + ∑ j ∈ J, X_L[j.val]'j.isLt ∈ box d t := by
        refine mem_box_iff.2 fun r ↦ ?_
        have htot_r := mem_box_iff.1 htot r
        simp only [Pi.add_apply, Finset.sum_apply] at htot_r ⊢
        have hsub_le : ∑ j ∈ J, (X_L[j.val]'j.isLt) r ≤ ∑ j ∈ I, (X_L[j.val]'j.isLt) r :=
          Finset.sum_le_sum_of_subset hJI
        omega
      have hstep_mem : z₀ + ∑ j ∈ J, X_L[j.val]'j.isLt ∈
          (acc + insert 0 (hashBucket X_L h k)) ∩ box d t := by
        refine Finset.mem_inter.2 ⟨?_, hbox'⟩
        have h0 : (0 : Fin d → ℕ) ∈ insert 0 (hashBucket X_L h k) := Finset.mem_insert_self ..
        simpa using Finset.add_mem_add hmem h0
      have hrec := ih ((acc + insert 0 (hashBucket X_L h k)) ∩ box d t)
        (c₀ + (solve acc (insert 0 (hashBucket X_L h k)) t).2)
        J hnod' hJI (fun j hj hks ↦ hJnot j hj (List.mem_cons_of_mem k hks)) hstep_mem
      have hfilt_eq : I.filter (fun j ↦ j ∈ J ∨ h j ∈ k :: ks) =
          I.filter (fun j ↦ j ∈ J ∨ h j ∈ ks) := by
        ext j
        simp only [Finset.mem_filter, List.mem_cons]
        constructor
        · rintro ⟨hjI, hjJ | hjk | hjks⟩
          · exact ⟨hjI, Or.inl hjJ⟩
          · exact absurd hjk (hex j hjI)
          · exact ⟨hjI, Or.inr hjks⟩
        · rintro ⟨hjI, hjJ | hjks⟩
          · exact ⟨hjI, Or.inl hjJ⟩
          · exact ⟨hjI, Or.inr (Or.inr hjks)⟩
      rwa [hfilt_eq]

private theorem foldl_union_fst_eq {α : Type*} [DecidableEq α] {β : Type*} [DecidableEq β]
    (f : β → Finset α × ℝ) (l : List β) (U : Finset α) (c : ℝ) :
    (l.foldl (fun accCost x ↦
      let r := f x
      (accCost.1 ∪ r.1, accCost.2 + r.2 + ((r.1.card + 1 : ℕ) : ℝ))) (U, c)).1 =
      U ∪ (l.toFinset).biUnion (fun x ↦ (f x).1) := by
  induction l generalizing U c with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.toFinset_cons, Finset.biUnion_insert]
    rw [ih, Finset.union_assoc]

private theorem foldl_union_snd_eq {α : Type*} [DecidableEq α] {β : Type*}
    (f : β → Finset α × ℝ) (l : List β) (U : Finset α) (c : ℝ) :
    (l.foldl (fun accCost x ↦
      let r := f x
      (accCost.1 ∪ r.1, accCost.2 + r.2 + ((r.1.card + 1 : ℕ) : ℝ))) (U, c)).2 =
      c + (l.map fun x ↦ (f x).2 + (((f x).1.card + 1 : ℕ) : ℝ)).sum := by
  induction l generalizing U c with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]; ring

/-- Exact correctness of `largeItemsHashRun` for any exact prefix-restricted sumset solver
(`lem:large-items-high-dim`, `main.tex:561-568`). -/
theorem largeItemsHashRun_eq {d : ℕ}
    {solve : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → Option (Finset (Fin d → ℕ)) × ℝ}
    {t : ℕ} (hsolve : ∀ A B, (solve A B t).1 = some ((A + B) ∩ box d t))
    {γ : ℝ} (hγ : 0 < γ) (X_L : List (Fin d → ℕ)) (Z : Finset (Fin d → ℕ))
    (hZ : Z ⊆ box d t)
    (hXL : ∀ x ∈ X_L, ∃ i : Fin d, γ * (t : ℝ) ≤ (x i : ℝ) ∧ 0 < x i) :
    (largeItemsHashRun solve γ X_L Z t).1 =
      (Z + subsetSumsUpTo d (X_L : Multiset (Fin d → ℕ)) t) ∩ box d t := by
  unfold largeItemsHashRun
  dsimp only
  set m := ⌈(d : ℝ) / γ⌉₊
  set n := X_L.length
  set D := rsDegree n
  set p := rsPrime n m
  set hp := rsPrime_pos n m
  set Z' := (Z + subsetSumsUpTo d (X_L : Multiset (Fin d → ℕ)) t) ∩ box d t
  rw [foldl_union_fst_eq, Finset.empty_union]
  refine Finset.Subset.antisymm ?_ ?_
  · refine Finset.biUnion_subset.2 fun a _ ↦ ?_
    exact foldl_bucket_fst_subset hsolve X_L (rsHash p D n hp a) Z hZ
      (List.finRange p) Z 0 (List.nodup_finRange p)
      (fun z hz ↦ ⟨z, hz, ∅, by simp, by simp⟩) hZ
  · intro z' hz'
    obtain ⟨hadd, hz'box⟩ := Finset.mem_inter.1 hz'
    obtain ⟨z₀, hz₀, s, hs, rfl⟩ := Finset.mem_add.1 hadd
    obtain ⟨I, rfl⟩ := (mem_subsetSums_list_iff X_L s).1 (mem_subsetSumsUpTo_iff.1 hs).1
    have hIcard : I.card ≤ m := largeItems_subset_card_le hγ hXL hz'box
    obtain ⟨a, ha⟩ := exists_rsHash_injOn n m I hIcard
    refine Finset.mem_biUnion.2 ⟨a, List.mem_toFinset.2 (List.mem_finRange a), ?_⟩
    have hmem := foldl_bucket_mem_of_inj hsolve X_L (rsHash p D n hp a) ha z₀ hz'box
      (List.finRange p) Z 0 ∅ (List.nodup_finRange p) (Finset.empty_subset I) (by simp)
      (by simpa using hz₀)
    have hfilt : I.filter (fun j ↦ j ∈ (∅ : Finset (Fin n)) ∨
        rsHash p D n hp a j ∈ List.finRange p) = I := by
      ext j; simp [List.mem_finRange]
    simpa [hfilt] using hmem

/-! ### Lemma 4.2 (`lem:large-items-high-dim`) and Lemma 3.1 (`lem:large-items`) -/

/-- Las Vegas high-dimensional large-items algorithm (`lem:large-items-high-dim`,
`main.tex:555-573`), instantiating `largeItemsHashRun` with `prefixSumsetLvExec`. -/
noncomputable def largeItemsLvExec (d : ℕ) (C_conv : ℝ) (γ : ℝ)
    (X_L : List (Fin d → ℕ)) (Z : Finset (Fin d → ℕ)) (t : ℕ) :
    Finset (Fin d → ℕ) × ℝ :=
  largeItemsHashRun (prefixSumsetLvExec d C_conv) γ X_L Z t

/-- Deterministic high-dimensional large-items algorithm (`main.tex:572`), instantiating
`largeItemsHashRun` with `prefixSumsetDetExec`. -/
noncomputable def largeItemsDetExec (d : ℕ) (C_conv : ℝ) (q : ℕ) (γ : ℝ)
    (X_L : List (Fin d → ℕ)) (Z : Finset (Fin d → ℕ)) (t : ℕ) :
    Finset (Fin d → ℕ) × ℝ :=
  largeItemsHashRun (prefixSumsetDetExec d C_conv q) γ X_L Z t

/-- Explicit constant for the Las Vegas Lemma 4.2 running-time bound. -/
@[expose]
noncomputable def largeItemsLvConst (d : ℕ) (C_conv : ℝ) : ℝ :=
  512 * (lvPrefixConst d C_conv + 1)

/-- Nonnegativity of `largeItemsLvConst`. -/
theorem largeItemsLvConst_nonneg (d : ℕ) (C_conv : ℝ) : 0 ≤ largeItemsLvConst d C_conv := by
  unfold largeItemsLvConst
  have := lvPrefixConst_ge_one d C_conv
  positivity

/-- Explicit constant for the deterministic Lemma 4.2 running-time bound. -/
@[expose]
noncomputable def largeItemsDetConst (d : ℕ) (C_conv : ℝ) : ℝ :=
  512 * (detPrefixConst d C_conv + 1)

private theorem rsPrime_real_le (n m : ℕ) :
    (rsPrime n m : ℝ) ≤
      8 * (((m : ℝ) + 1) ^ 2) * (Real.log ((n : ℝ) + 2) + 1) := by
  have h1 : (rsPrime n m : ℝ) ≤ 2 * (max 2 (m * m * (rsDegree n + 1)) : ℕ) := by
    exact_mod_cast rsPrime_le n m
  have hdeg : (rsDegree n : ℝ) ≤ 2 * Real.log ((n : ℝ) + 2) := by
    have hmono : rsDegree n ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
    exact (Nat.cast_le.2 hmono).trans (natLog2_le_two_mul_realLog n)
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hmax : (max 2 (m * m * (rsDegree n + 1)) : ℕ) ≤ 2 + m * m * (rsDegree n + 1) := by
    exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hmax_r : ((max 2 (m * m * (rsDegree n + 1)) : ℕ) : ℝ) ≤
      2 + (m : ℝ) * (m : ℝ) * ((rsDegree n : ℝ) + 1) := by
    exact_mod_cast hmax
  have hm_sq : (m : ℝ) * (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have h1_le : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hdeg1 : (rsDegree n : ℝ) + 1 ≤ 2 * (Real.log ((n : ℝ) + 2) + 1) := by linarith
  have hprod : (m : ℝ) * (m : ℝ) * ((rsDegree n : ℝ) + 1) ≤
      ((m : ℝ) + 1) ^ 2 * (2 * (Real.log ((n : ℝ) + 2) + 1)) :=
    mul_le_mul hm_sq hdeg1 (by positivity) (by positivity)
  have h2_le : (2 : ℝ) ≤ 2 * (((m : ℝ) + 1) ^ 2 * (Real.log ((n : ℝ) + 2) + 1)) := by
    nlinarith
  nlinarith

private theorem foldl_bucket_cost_le {d p : ℕ}
    {solve : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → Option (Finset (Fin d → ℕ)) × ℝ}
    {t : ℕ} (hsolve : ∀ A B, (solve A B t).1 = some ((A + B) ∩ box d t))
    (X_L : List (Fin d → ℕ)) (h : Fin X_L.length → Fin p)
    (Z Z' : Finset (Fin d → ℕ)) (hZ : Z ⊆ box d t)
    (hZ'_eq : Z' = (Z + subsetSumsUpTo d (X_L : Multiset (Fin d → ℕ)) t) ∩ box d t)
    {M : ℝ} (hM : 0 ≤ M)
    (hcost : ∀ A B, A ⊆ Z' → ((A + B) ∩ box d t) ⊆ Z' → B.card ≤ X_L.length + 1 →
      (solve A B t).2 ≤ M * prefixPhi d A.card B.card ((A + B) ∩ box d t).card) :
    ∀ (ks : List (Fin p)) (acc : Finset (Fin d → ℕ)) (c₀ : ℝ),
      ks.Nodup →
      (∀ z ∈ acc, ∃ z₀ ∈ Z, ∃ I : Finset (Fin X_L.length),
        (∀ j ∈ I, h j ∉ ks) ∧ z = z₀ + ∑ j ∈ I, X_L[j.val]'j.isLt) →
      acc ⊆ box d t →
      (ks.foldl (fun accCost k ↦
        let Bk := insert (0 : Fin d → ℕ) (hashBucket X_L h k)
        let r := solve accCost.1 Bk t
        (r.1.getD ∅, accCost.2 + r.2)) (acc, c₀)).2 ≤
        c₀ + M * ((ks.map fun k ↦ ((hashBucket X_L h k).card : ℝ)).sum +
          (ks.length : ℝ) * (3 * ((Z'.card : ℝ) + 1) *
            ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) := by
  intro ks
  induction ks with
  | nil => intro acc c₀ _ _ _; simp
  | cons k ks ih =>
    intro acc c₀ hnod hacc hbox
    obtain ⟨hk_not, hnod'⟩ := List.nodup_cons.1 hnod
    have hacc_sub : acc ⊆ Z' := by
      rw [hZ'_eq]
      exact foldl_bucket_fst_subset hsolve X_L h Z hZ [] acc 0 List.nodup_nil
        (fun z hz ↦ by
          obtain ⟨z₀, hz₀, I, _, rfl⟩ := hacc z hz
          exact ⟨z₀, hz₀, I, by simp, rfl⟩) hbox
    set Bk := insert (0 : Fin d → ℕ) (hashBucket X_L h k)
    set acc1 := (acc + Bk) ∩ box d t
    have hacc1_inv : ∀ z ∈ acc1, ∃ z₀ ∈ Z, ∃ I : Finset (Fin X_L.length),
        (∀ j ∈ I, h j ∉ ks) ∧ z = z₀ + ∑ j ∈ I, X_L[j.val]'j.isLt := by
      intro z hz
      obtain ⟨hadd, _⟩ := Finset.mem_inter.1 hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hadd
      obtain ⟨z₀, hz₀, I, hI, rfl⟩ := hacc a ha
      rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact ⟨z₀, hz₀, I, fun j hj hm ↦ hI j hj (List.mem_cons_of_mem k hm), by simp⟩
      · obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.1 hb'
        have hj₀k : h j₀ = k := (Finset.mem_filter.1 hj₀).2
        have hj₀_not : j₀ ∉ I := fun hm ↦ hI j₀ hm (by rw [hj₀k]; exact List.mem_cons_self ..)
        refine ⟨z₀, hz₀, insert j₀ I, fun j hj hm ↦ ?_, by rw [Finset.sum_insert hj₀_not]; abel⟩
        rcases Finset.mem_insert.1 hj with rfl | hjI
        · rw [hj₀k] at hm; exact hk_not hm
        · exact hI j hjI (List.mem_cons_of_mem k hm)
    have hacc1_sub : acc1 ⊆ Z' := by
      rw [hZ'_eq]
      exact foldl_bucket_fst_subset hsolve X_L h Z hZ [] acc1 0 List.nodup_nil
        (fun z hz ↦ by
          obtain ⟨z₀, hz₀, I, _, rfl⟩ := hacc1_inv z hz
          exact ⟨z₀, hz₀, I, by simp, rfl⟩) Finset.inter_subset_right
    have hhb_le : (hashBucket X_L h k).card ≤ X_L.length := by
      calc
        (hashBucket X_L h k).card ≤ ∑ k' : Fin p, (hashBucket X_L h k').card :=
          Finset.single_le_sum (f := fun k' : Fin p ↦ (hashBucket X_L h k').card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
        _ ≤ X_L.length := sum_card_hashBucket_le X_L h
    have hBk_le : Bk.card ≤ (hashBucket X_L h k).card + 1 := Finset.card_insert_le _ _
    have hstep_cost : (solve acc Bk t).2 ≤
        M * (((hashBucket X_L h k).card : ℝ) +
          3 * ((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
      have h1 := hcost acc Bk hacc_sub hacc1_sub (hBk_le.trans (Nat.add_le_add_right hhb_le 1))
      have hphi := (prefixPhi_mono (Finset.card_le_card hacc_sub) hBk_le
        (Finset.card_le_card hacc1_sub)).trans (prefixPhi_large_step_le d Z'.card _ _ hhb_le)
      exact h1.trans (mul_le_mul_of_nonneg_left hphi hM)
    rw [List.foldl_cons]
    dsimp only
    rw [hsolve, Option.getD_some]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have htail := ih acc1 (c₀ + (solve acc Bk t).2) hnod' hacc1_inv Finset.inter_subset_right
    linarith

/-- **Lemma 4.2 (`lem:large-items-high-dim`, Las Vegas, `main.tex:555-573`)**:
Given `d : ℕ`, `γ > 0`, `Z ⊆ [0 .. t]^d`, and `X_L ⊆ [0 .. t]^d \ [0 .. γ t]^d`,
`largeItemsLvExec` computes `Z' = (Z + subsetSumsUpTo d X_L t) ∩ [0 .. t]^d` exactly in time
`O((⌈d/γ⌉ + 1)^4 * (|X_L| + (|Z'| + 1) * (|X_L| + 1)^(1 - 1/(d+1))) *`
`(log((|Z'| + 1)(|X_L| + 1) + 2))^(2d + 3))`. -/
theorem largeItems_lv_theorem (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (γ : ℝ) (hγ : 0 < γ)
    (X_L : List (Fin d → ℕ)) (Z : Finset (Fin d → ℕ)) (t : ℕ)
    (hZ : Z ⊆ box d t)
    (hXL : ∀ x ∈ X_L, ∃ i : Fin d, γ * (t : ℝ) ≤ (x i : ℝ) ∧ 0 < x i) :
    let res := largeItemsLvExec d C_conv γ X_L Z t
    let Z' := (Z + subsetSumsUpTo d (X_L : Multiset (Fin d → ℕ)) t) ∩ box d t
    res.1 = Z' ∧
    res.2 ≤ largeItemsLvConst d C_conv *
      (((⌈(d : ℝ) / γ⌉₊ : ℝ) + 1) ^ 4) *
      ((X_L.length : ℝ) +
        ((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
      (Real.log (((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) + 2) + 1) ^ (2 * d + 3) := by
  dsimp only
  set m := ⌈(d : ℝ) / γ⌉₊
  set n := X_L.length
  set D := rsDegree n
  set p := rsPrime n m
  set hp := rsPrime_pos n m
  set Z' := (Z + subsetSumsUpTo d (X_L : Multiset (Fin d → ℕ)) t) ∩ box d t
  have hsolve : ∀ A B, (prefixSumsetLvExec d C_conv A B t).1 = some ((A + B) ∩ box d t) :=
    fun A B ↦ (prefixSumset_lv_theorem d C_conv hC A B t).1
  refine ⟨largeItemsHashRun_eq hsolve hγ X_L Z hZ hXL, ?_⟩
  unfold largeItemsLvExec largeItemsHashRun
  dsimp only
  rw [foldl_union_snd_eq]
  set Llog : ℝ := Real.log (((Z'.card : ℝ) + 1) * ((n : ℝ) + 1) + 2) + 1
  set M_step : ℝ := lvPrefixConst d C_conv * Llog ^ (2 * d + 1)
  have hlog_nn : 0 ≤ Real.log (((Z'.card : ℝ) + 1) * ((n : ℝ) + 1) + 2) :=
    Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) Z'.card, Nat.cast_nonneg (α := ℝ) n])
  have hLlog1 : 1 ≤ Llog := by dsimp only [Llog]; linarith
  have hlv_ge1 : 1 ≤ lvPrefixConst d C_conv := lvPrefixConst_ge_one d C_conv
  have hM_nn : 0 ≤ M_step := by dsimp only [M_step]; positivity
  have hstep_bound : ∀ A B, A ⊆ Z' → ((A + B) ∩ box d t) ⊆ Z' → B.card ≤ n + 1 →
      (prefixSumsetLvExec d C_conv A B t).2 ≤
        M_step * prefixPhi d A.card B.card ((A + B) ∩ box d t).card := by
    intro A B hAZ _ hBn
    have hth := (prefixSumset_lv_theorem d C_conv hC A B t).2
    have hAB_le : (A.card : ℝ) * (B.card : ℝ) + 2 ≤
        ((Z'.card : ℝ) + 1) * ((n : ℝ) + 1) + 2 := by
      have hA : (A.card : ℝ) ≤ (Z'.card : ℝ) + 1 := by
        have := Nat.cast_le (α := ℝ).2 (Finset.card_le_card hAZ); linarith
      have hB : (B.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hBn
      linarith [mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity)]
    have hlog_le : Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1 ≤ Llog := by
      dsimp only [Llog]
      linarith [Real.log_le_log (by positivity) hAB_le]
    have hpow_le : (Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1) ^ (2 * d + 1) ≤
        Llog ^ (2 * d + 1) :=
      pow_le_pow_left₀ (by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) + 2 by
          nlinarith [Nat.cast_nonneg (α := ℝ) A.card, Nat.cast_nonneg (α := ℝ) B.card])
        linarith) hlog_le _
    have hphi_nn : 0 ≤ prefixPhi d A.card B.card ((A + B) ∩ box d t).card :=
      prefixPhi_nonneg d A.card B.card _
    calc
      (prefixSumsetLvExec d C_conv A B t).2
        ≤ lvPrefixConst d C_conv * prefixPhi d A.card B.card ((A + B) ∩ box d t).card *
            (Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1) ^ (2 * d + 1) := hth
      _ ≤ lvPrefixConst d C_conv * prefixPhi d A.card B.card ((A + B) ∩ box d t).card *
            Llog ^ (2 * d + 1) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = _ := by dsimp only [M_step]; ring
  set Q : ℝ := (n : ℝ) + ((Z'.card : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))
  have hp_nn_exp : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by
    have : 1 / ((d : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
    linarith
  have hn_rpow_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hp_nn_exp
  have hQ_ge1 : 1 ≤ Q := by
    dsimp only [Q]
    have : (1 : ℝ) ≤ ((Z'.card : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) Z'.card]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hperHash_le : ∀ a : Fin p,
      ((List.finRange p).foldl (fun accCost k ↦
          let Bk := insert (0 : Fin d → ℕ) (hashBucket X_L (rsHash p D n hp a) k)
          let r := prefixSumsetLvExec d C_conv accCost.1 Bk t
          (r.1.getD ∅, accCost.2 + r.2)) (Z, 0)).2 +
        ((((List.finRange p).foldl (fun accCost k ↦
          let Bk := insert (0 : Fin d → ℕ) (hashBucket X_L (rsHash p D n hp a) k)
          let r := prefixSumsetLvExec d C_conv accCost.1 Bk t
          (r.1.getD ∅, accCost.2 + r.2)) (Z, 0)).1.card + 1 : ℕ) : ℝ) ≤
        M_step * ((n : ℝ) + 4 * (p : ℝ) *
          (((Z'.card : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) := by
    intro a
    have hfold := foldl_bucket_cost_le hsolve X_L (rsHash p D n hp a) Z Z' hZ rfl hM_nn hstep_bound
      (List.finRange p) Z 0 (List.nodup_finRange p) (fun z hz ↦ ⟨z, hz, ∅, by simp, by simp⟩) hZ
    have hsub := foldl_bucket_fst_subset hsolve X_L (rsHash p D n hp a) Z hZ
      (List.finRange p) Z 0 (List.nodup_finRange p) (fun z hz ↦ ⟨z, hz, ∅, by simp, by simp⟩) hZ
    have hcard_out : (((List.finRange p).foldl (fun accCost k ↦
          let Bk := insert (0 : Fin d → ℕ) (hashBucket X_L (rsHash p D n hp a) k)
          let r := prefixSumsetLvExec d C_conv accCost.1 Bk t
          (r.1.getD ∅, accCost.2 + r.2)) (Z, 0)).1.card + 1 : ℝ) ≤ (Z'.card : ℝ) + 1 := by
      have := Nat.cast_le (α := ℝ).2 (Finset.card_le_card hsub); linarith
    have hsum_hb : ((List.finRange p).map fun k ↦
        ((hashBucket X_L (rsHash p D n hp a) k).card : ℝ)).sum ≤ (n : ℝ) := by
      have heq : ((List.finRange p).map fun k ↦
          ((hashBucket X_L (rsHash p D n hp a) k).card : ℝ)).sum =
          ∑ k : Fin p, ((hashBucket X_L (rsHash p D n hp a) k).card : ℝ) := by
        rw [← Fin.sum_univ_def]
      rw [heq]
      exact_mod_cast sum_card_hashBucket_le X_L (rsHash p D n hp a)
    have hlen : ((List.finRange p).length : ℝ) = (p : ℝ) := by simp
    have hM1 : 1 ≤ M_step := by
      dsimp only [M_step]; exact one_le_mul_of_one_le_of_one_le hlv_ge1 (one_le_pow₀ hLlog1)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hcard_le : (Z'.card : ℝ) + 1 ≤ M_step * ((p : ℝ) *
        (((Z'.card : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) := by
      have h1 : (Z'.card : ℝ) + 1 ≤
          ((Z'.card : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
        le_mul_of_one_le_right (by positivity) hn_rpow_ge1
      have h2 : (1 : ℝ) ≤ M_step * (p : ℝ) := one_le_mul_of_one_le_of_one_le hM1 hp1
      nlinarith
    push_cast
    rw [hlen, zero_add] at hfold
    nlinarith
  set hashTerm : Fin p → ℝ := fun a ↦
    ((List.finRange p).foldl (fun accCost k ↦
        let Bk := insert (0 : Fin d → ℕ) (hashBucket X_L (rsHash p D n hp a) k)
        let r := prefixSumsetLvExec d C_conv accCost.1 Bk t
        (r.1.getD ∅, accCost.2 + r.2)) (Z, 0)).2 +
      ((((List.finRange p).foldl (fun accCost k ↦
        let Bk := insert (0 : Fin d → ℕ) (hashBucket X_L (rsHash p D n hp a) k)
        let r := prefixSumsetLvExec d C_conv accCost.1 Bk t
        (r.1.getD ∅, accCost.2 + r.2)) (Z, 0)).1.card + 1 : ℕ) : ℝ)
  have hsum_all : ((List.finRange p).map hashTerm).sum ≤
      4 * (p : ℝ) ^ 2 * M_step * Q := by
    have hle : ∀ x ∈ (List.finRange p).map hashTerm, x ≤ 4 * (p : ℝ) * M_step * Q := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
      refine (hperHash_le a).trans ?_
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have h1 : (n : ℝ) + 4 * (p : ℝ) *
          (((Z'.card : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) ≤
          4 * (p : ℝ) * Q := by
        dsimp only [Q]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        M_step * _ ≤ M_step * (4 * (p : ℝ) * Q) := mul_le_mul_of_nonneg_left h1 hM_nn
        _ = 4 * (p : ℝ) * M_step * Q := by ring
    calc
      ((List.finRange p).map hashTerm).sum ≤ (((List.finRange p).map hashTerm).length : ℝ) *
          (4 * (p : ℝ) * M_step * Q) :=
        (List.sum_le_length_nsmul _ _ hle).trans_eq (nsmul_eq_mul _ _)
      _ = 4 * (p : ℝ) ^ 2 * M_step * Q := by rw [List.length_map, List.length_finRange]; ring
  have hlogn_le : Real.log ((n : ℝ) + 2) + 1 ≤ Llog := by
    dsimp only [Llog]
    have hle : (n : ℝ) + 2 ≤ ((Z'.card : ℝ) + 1) * ((n : ℝ) + 1) + 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) Z'.card, Nat.cast_nonneg (α := ℝ) n]
    linarith [Real.log_le_log (by positivity) hle]
  have hp_bound : (p : ℝ) ≤ 8 * (((m : ℝ) + 1) ^ 2) * Llog :=
    (rsPrime_real_le n m).trans (mul_le_mul_of_nonneg_left hlogn_le (by positivity))
  have hp2_bound : (p : ℝ) ^ 2 ≤ 64 * (((m : ℝ) + 1) ^ 4) * Llog ^ 2 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_bound 2
    calc
      (p : ℝ) ^ 2 ≤ (8 * ((m : ℝ) + 1) ^ 2 * Llog) ^ 2 := h1
      _ = 64 * ((m : ℝ) + 1) ^ 4 * Llog ^ 2 := by ring
  have hbuild_le : ((p * (n * (D + 1) + p) : ℕ) : ℝ) ≤
      128 * (((m : ℝ) + 1) ^ 4) * Q * Llog ^ 2 := by
    have hD1 : (D : ℝ) + 1 ≤ 2 * Llog := by
      have h1 : (D : ℝ) ≤ 2 * Real.log ((n : ℝ) + 2) :=
        (Nat.cast_le.2 (Nat.log_mono_right (by omega : n + 1 ≤ n + 2))).trans
          (natLog2_le_two_mul_realLog n)
      linarith
    have hnQ : (n : ℝ) ≤ Q := by
      dsimp only [Q]; linarith [show (0 : ℝ) ≤ ((Z'.card : ℝ) + 1) *
        ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) by positivity]
    have hterm1 : (p : ℝ) * ((n : ℝ) * ((D : ℝ) + 1)) ≤
        16 * (((m : ℝ) + 1) ^ 4) * Q * Llog ^ 2 := by
      have hm24 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 4 := by
        have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        nlinarith
      have hprod1 : (n : ℝ) * ((D : ℝ) + 1) ≤ Q * (2 * Llog) :=
        mul_le_mul hnQ hD1 (by positivity) (by linarith)
      calc
        (p : ℝ) * ((n : ℝ) * ((D : ℝ) + 1))
          ≤ (8 * ((m : ℝ) + 1) ^ 2 * Llog) * (Q * (2 * Llog)) :=
            mul_le_mul hp_bound hprod1 (by positivity) (by positivity)
        _ = 16 * ((m : ℝ) + 1) ^ 2 * Q * Llog ^ 2 := by ring
        _ ≤ 16 * ((m : ℝ) + 1) ^ 4 * Q * Llog ^ 2 := by
            have hnn : 0 ≤ 16 * Q * Llog ^ 2 := by positivity
            nlinarith
    have hterm2 : (p : ℝ) * (p : ℝ) ≤ 64 * (((m : ℝ) + 1) ^ 4) * Q * Llog ^ 2 := by
      calc
        (p : ℝ) * (p : ℝ) = (p : ℝ) ^ 2 := (sq _).symm
        _ ≤ 64 * ((m : ℝ) + 1) ^ 4 * Llog ^ 2 := hp2_bound
        _ ≤ 64 * ((m : ℝ) + 1) ^ 4 * Llog ^ 2 * Q :=
            le_mul_of_one_le_right (by positivity) hQ_ge1
        _ = 64 * ((m : ℝ) + 1) ^ 4 * Q * Llog ^ 2 := by ring
    push_cast
    linarith [show (p : ℝ) * ((n : ℝ) * ((D : ℝ) + 1) + (p : ℝ)) =
      (p : ℝ) * ((n : ℝ) * ((D : ℝ) + 1)) + (p : ℝ) * (p : ℝ) by ring,
      show (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 4 * Q * Llog ^ 2 by positivity]
  have hbuild_le' : ((p * (n * (D + 1) + p) : ℕ) : ℝ) ≤
      128 * (lvPrefixConst d C_conv + 1) * (((m : ℝ) + 1) ^ 4) * Q * Llog ^ (2 * d + 3) := by
    have hpow : Llog ^ 2 ≤ Llog ^ (2 * d + 3) := pow_le_pow_right₀ hLlog1 (by omega)
    have hcoef : (1 : ℝ) ≤ lvPrefixConst d C_conv + 1 := by linarith
    calc
      ((p * (n * (D + 1) + p) : ℕ) : ℝ)
        ≤ 128 * ((m : ℝ) + 1) ^ 4 * Q * Llog ^ 2 := hbuild_le
      _ ≤ 128 * ((m : ℝ) + 1) ^ 4 * Q * Llog ^ (2 * d + 3) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (lvPrefixConst d C_conv + 1) * (128 * ((m : ℝ) + 1) ^ 4 * Q * Llog ^ (2 * d + 3)) :=
          le_mul_of_one_le_left (by positivity) hcoef
      _ = _ := by ring
  have hmain_le : 4 * (p : ℝ) ^ 2 * M_step * Q ≤
      256 * (lvPrefixConst d C_conv + 1) * (((m : ℝ) + 1) ^ 4) * Q * Llog ^ (2 * d + 3) := by
    have hlv_le : lvPrefixConst d C_conv ≤ lvPrefixConst d C_conv + 1 := by linarith
    calc
      4 * (p : ℝ) ^ 2 * M_step * Q
        ≤ 4 * (64 * ((m : ℝ) + 1) ^ 4 * Llog ^ 2) * M_step * Q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2_bound (by norm_num)) hM_nn)
            (by linarith)
      _ = 256 * lvPrefixConst d C_conv * ((m : ℝ) + 1) ^ 4 * Q *
          (Llog ^ 2 * Llog ^ (2 * d + 1)) := by dsimp only [M_step]; ring
      _ = 256 * lvPrefixConst d C_conv * ((m : ℝ) + 1) ^ 4 * Q * Llog ^ (2 * d + 3) := by
          rw [← pow_add]; congr 2; omega
      _ ≤ 256 * (lvPrefixConst d C_conv + 1) * ((m : ℝ) + 1) ^ 4 * Q * Llog ^ (2 * d + 3) := by
          have hnn : 0 ≤ 256 * ((m : ℝ) + 1) ^ 4 * Q * Llog ^ (2 * d + 3) := by positivity
          nlinarith
  unfold largeItemsLvConst
  have hnn_tot : 0 ≤ (lvPrefixConst d C_conv + 1) * (((m : ℝ) + 1) ^ 4) * Q *
      Llog ^ (2 * d + 3) := by positivity
  linarith

/-- Corollary of Lemma 4.2 when `|X_L| ≤ |Z'|` (for instance when `0 ∈ Z` and `X_L.Nodup`):
absorbs the linear input-scanning term `|X_L|` into `(|Z'| + 1) * (|X_L| + 1)^(1 - 1/(d+1))`. -/
theorem largeItems_lv_bound_of_card_le (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (γ : ℝ) (hγ : 0 < γ)
    (X_L : List (Fin d → ℕ)) (Z : Finset (Fin d → ℕ)) (t : ℕ)
    (hZ : Z ⊆ box d t)
    (hXL : ∀ x ∈ X_L, ∃ i : Fin d, γ * (t : ℝ) ≤ (x i : ℝ) ∧ 0 < x i)
    (hcard : X_L.length ≤ ((Z + subsetSumsUpTo d (X_L : Multiset (Fin d → ℕ)) t) ∩ box d t).card) :
    let res := largeItemsLvExec d C_conv γ X_L Z t
    let Z' := (Z + subsetSumsUpTo d (X_L : Multiset (Fin d → ℕ)) t) ∩ box d t
    res.1 = Z' ∧
    res.2 ≤ 2 * largeItemsLvConst d C_conv *
      (((⌈(d : ℝ) / γ⌉₊ : ℝ) + 1) ^ 4) *
      ((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) *
      (Real.log (((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) + 2) + 1) ^ (2 * d + 3) := by
  dsimp only
  set Z' := (Z + subsetSumsUpTo d (X_L : Multiset (Fin d → ℕ)) t) ∩ box d t
  have hbase := largeItems_lv_theorem d C_conv hC γ hγ X_L Z t hZ hXL
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  have hn_le : (X_L.length : ℝ) ≤
      ((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) := by
    have h1 : (X_L.length : ℝ) ≤ (Z'.card : ℝ) + 1 := by
      have : (X_L.length : ℝ) ≤ (Z'.card : ℝ) := Nat.cast_le.2 hcard
      linarith
    have hp_nn : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by
      have : 1 / ((d : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
      linarith
    have hpow : (1 : ℝ) ≤ ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) X_L.length]) hp_nn
    exact h1.trans (le_mul_of_one_le_right (by positivity) hpow)
  have hsum_le : (X_L.length : ℝ) +
      ((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤
      2 * (((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
    linarith
  have hlv_nn : 0 ≤ largeItemsLvConst d C_conv := largeItemsLvConst_nonneg d C_conv
  have hlog_nn : 0 ≤ Real.log (((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) + 2) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) + 2 by
      nlinarith [Nat.cast_nonneg (α := ℝ) Z'.card, Nat.cast_nonneg (α := ℝ) X_L.length])
    linarith
  calc
    largeItemsLvConst d C_conv * (((⌈(d : ℝ) / γ⌉₊ : ℝ) + 1) ^ 4) *
        ((X_L.length : ℝ) +
          ((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
        (Real.log (((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) + 2) + 1) ^ (2 * d + 3)
      ≤ largeItemsLvConst d C_conv * (((⌈(d : ℝ) / γ⌉₊ : ℝ) + 1) ^ 4) *
          (2 * (((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) *
          (Real.log (((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) + 2) + 1) ^ (2 * d + 3) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
    _ = _ := by ring

/-- One-dimensional Las Vegas large-items algorithm (`lem:large-items`, `main.tex:388-399`),
lifting `X_L : List ℕ` and `Z : Finset ℕ` into dimension `1` via `vec1Equiv`. -/
noncomputable def largeItems1DLvExec (C_conv : ℝ) (γ : ℝ)
    (X_L : List ℕ) (Z : Finset ℕ) (t : ℕ) : Finset ℕ × ℝ :=
  let res := largeItemsLvExec 1 C_conv γ (X_L.map vec1Equiv.symm) (Z.image vec1Equiv.symm) t
  (res.1.image vec1Equiv, res.2)

/-- **Lemma 3.1 (`lem:large-items`, `main.tex:388-399`)**:
Given `γ > 0`, `X_L ⊆ [γ t, t]` (with `0 < x` for `x ∈ X_L`), and `Z ⊆ [0 .. t]`,
`largeItems1DLvExec` computes `Z' = (Z + subsetSumsUpTo1D X_L t) ∩ [0 .. t]` exactly in time
`O((⌈1/γ⌉ + 1)^4 * (|X_L| + (|Z'| + 1) * sqrt(|X_L| + 1)) * (log((|Z'| + 1)(|X_L| + 1) + 2))^5)`. -/
theorem largeItems_1d_theorem (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (γ : ℝ) (hγ : 0 < γ)
    (X_L : List ℕ) (Z : Finset ℕ) (t : ℕ)
    (hZ : ∀ z ∈ Z, z ≤ t)
    (hXL : ∀ x ∈ X_L, γ * (t : ℝ) ≤ (x : ℝ) ∧ 0 < x) :
    let res := largeItems1DLvExec C_conv γ X_L Z t
    let Z' := (Z + subsetSumsUpTo1D (X_L : Multiset ℕ) t) ∩ Finset.range (t + 1)
    res.1 = Z' ∧
    res.2 ≤ largeItemsLvConst 1 C_conv *
      (((⌈(1 : ℝ) / γ⌉₊ : ℝ) + 1) ^ 4) *
      ((X_L.length : ℝ) + ((Z'.card : ℝ) + 1) * Real.sqrt ((X_L.length : ℝ) + 1)) *
      (Real.log (((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) + 2) + 1) ^ 5 := by
  dsimp only
  set X_L1 := X_L.map vec1Equiv.symm
  set Z1 := Z.image vec1Equiv.symm
  have hZ1 : Z1 ⊆ box 1 t := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
    exact mem_box_iff.2 fun i ↦ by
      have : i = 0 := Subsingleton.elim i 0
      subst this; exact hZ z hz
  have hXL1 : ∀ x ∈ X_L1, ∃ i : Fin 1, γ * (t : ℝ) ≤ (x i : ℝ) ∧ 0 < x i := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    exact ⟨0, hXL x hx⟩
  have hbase := largeItems_lv_theorem 1 C_conv hC γ hγ X_L1 Z1 t hZ1 hXL1
  set Z1' := (Z1 + subsetSumsUpTo 1 (X_L1 : Multiset (Fin 1 → ℕ)) t) ∩ box 1 t
  set Z' := (Z + subsetSumsUpTo1D (X_L : Multiset ℕ) t) ∩ Finset.range (t + 1)
  have hZ'_eq : Z1'.image vec1Equiv = Z' := by
    have hsub1 : (subsetSumsUpTo 1 (X_L1 : Multiset (Fin 1 → ℕ)) t).image vec1Equiv =
        subsetSumsUpTo1D (X_L : Multiset ℕ) t := by
      have hcoe : (X_L1 : Multiset (Fin 1 → ℕ)) = (X_L : Multiset ℕ).map vec1Equiv.symm := by
        simp [X_L1]
      rw [hcoe]
      exact subsetSumsUpTo_one_equiv (X_L : Multiset ℕ) t
    ext y
    simp only [Finset.mem_image, Z1', Z', Finset.mem_inter, Finset.mem_add, Finset.mem_range,
      Nat.lt_succ_iff, mem_box_iff]
    constructor
    · rintro ⟨v, ⟨⟨z1, hz1, s1, hs1, rfl⟩, hvbox⟩, rfl⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz1
      have hs_mem : vec1Equiv s1 ∈ subsetSumsUpTo1D (X_L : Multiset ℕ) t := by
        rw [← hsub1]; exact Finset.mem_image_of_mem _ hs1
      have hle : z + vec1Equiv s1 ≤ t := by simpa using hvbox 0
      refine ⟨⟨z, hz, vec1Equiv s1, hs_mem, ?_⟩, hle⟩
      simp
    · rintro ⟨⟨z, hz, s, hs, rfl⟩, hle⟩
      rw [← hsub1] at hs
      obtain ⟨s1, hs1, rfl⟩ := Finset.mem_image.1 hs
      refine ⟨vec1Equiv.symm z + s1, ⟨⟨vec1Equiv.symm z, Finset.mem_image_of_mem _ hz,
        s1, hs1, rfl⟩, fun i ↦ ?_⟩, by simp⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; simpa using hle
  have hcard_eq : Z1'.card = Z'.card := by
    rw [← hZ'_eq]
    exact (Finset.card_image_of_injective _ vec1Equiv.injective).symm
  have hlen_eq : X_L1.length = X_L.length := List.length_map _
  refine ⟨by rw [largeItems1DLvExec, hbase.1, hZ'_eq], ?_⟩
  have hsqrt : ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((1 : ℝ) + 1)) =
      Real.sqrt ((X_L.length : ℝ) + 1) := by
    rw [Real.sqrt_eq_rpow]
    congr 1; norm_num
  have h2 := hbase.2
  rw [hcard_eq, hlen_eq] at h2
  simpa only [largeItems1DLvExec, Nat.cast_one, hsqrt] using h2

end Papers.arxiv_2410_21942
