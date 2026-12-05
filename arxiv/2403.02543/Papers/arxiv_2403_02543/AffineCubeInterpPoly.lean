module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2403_02543.AffineCubeRREF
public import Papers.arxiv_2403_02543.FiniteFieldInterp

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Closed-Form Punctured Interpolation

Concrete `List ℕ` tensor-product interpolation over `(ZMod p)^(r + 1)` (`r ≤ 5`) and
`ComputableInPolyTime` certificates bridging directly to `FiniteFieldInterp`:

* `Papers.arxiv_2403_02543.gridIdx` / `gridEquiv`: little-endian base-`p` multi-index bijection.
* `Papers.arxiv_2403_02543.extFromUnitsNat`: closed-form extension from `F^r × F*` to `t_r = 0`.
* `Papers.arxiv_2403_02543.coeffMultiTableNat`: tensor-product monomial coefficient table.
* `Papers.arxiv_2403_02543.checkLowDegOnPuncturedNat_iff`: exact equivalence with
  `IsLowDegOnPunctured`.
* `Papers.arxiv_2403_02543.computableInPolyTime_checkLowDegOnPuncturedNat`: polynomial-time
  closed-form punctured low-degree check for `r ≤ 5`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped BigOperators
/-! ### Part 3: Closed-Form Tensor-Product Punctured Interpolation -/

/-- Little-endian base-`p` multi-index of `α : Fin k → Fin p`. -/
@[expose] def gridIdx (p : ℕ) {k : ℕ} (α : Fin k → Fin p) : ℕ :=
  ∑ i : Fin k, (α i).val * p ^ i.val

theorem gridIdx_eq (p : ℕ) {k : ℕ} (α : Fin k → Fin p) :
    gridIdx p α = ∑ i : Fin k, (α i).val * p ^ i.val := rfl

theorem gridIdx_lt {p k : ℕ} (hp : 0 < p) (α : Fin k → Fin p) :
    gridIdx p α < p ^ k := by
  induction k with
  | zero => simp [gridIdx]
  | succ k ih =>
    unfold gridIdx
    rw [Fin.sum_univ_castSucc, pow_succ]
    have h1 : (∑ i : Fin k, (α i.castSucc).val * p ^ i.val) < p ^ k := ih (fun i => α i.castSucc)
    have h2 : (α (Fin.last k)).val * p ^ k ≤ (p - 1) * p ^ k :=
      Nat.mul_le_mul_right _ (by have := (α (Fin.last k)).isLt; omega)
    have h3 : p ^ k + (p - 1) * p ^ k = p ^ k * p := by
      cases p with
      | zero => omega
      | succ p' => simp; ring
    exact (Nat.add_lt_add_of_lt_of_le h1 h2).trans_eq h3

theorem gridIdx_div_mod {p k : ℕ} (hp : 0 < p) (α : Fin k → Fin p) (a : Fin k) :
    (gridIdx p α / p ^ a.val) % p = (α a).val := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    unfold gridIdx
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ, pow_succ']
    have hsum : (∑ i : Fin k, (α i.succ).val * (p * p ^ i.val)) =
        p * ∑ i : Fin k, (α i.succ).val * p ^ i.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    refine Fin.cases ?_ (fun a' => ?_) a
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (α 0).isLt]
    · simp only [Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt (α 0).isLt, zero_add]
      exact ih (fun i => α i.succ) a'

/-- Base-`p` multi-index bijection `Fin (p ^ k) ≃ (Fin k → Fin p)`. -/
@[expose] def gridEquiv (p k : ℕ) (hp : 0 < p) : (Fin k → Fin p) ≃ Fin (p ^ k) where
  toFun α := ⟨gridIdx p α, gridIdx_lt hp α⟩
  invFun idx i := ⟨(idx.val / p ^ i.val) % p, Nat.mod_lt _ hp⟩
  left_inv α := funext fun a => Fin.ext (gridIdx_div_mod hp α a)
  right_inv idx := by
    apply Fin.ext
    dsimp only [gridIdx]
    suffices ∀ (k a : ℕ), a < p ^ k → (∑ i : Fin k, (a / p ^ i.val % p) * p ^ i.val) = a from
      this k idx.val idx.isLt
    intro k
    induction k with
    | zero => intro a ha; simp at ha ⊢; omega
    | succ k ih =>
      intro a ha
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.mul_one, Fin.val_succ, pow_succ']
      have hmul : (∑ i : Fin k, (a / (p * p ^ i.val) % p) * (p * p ^ i.val)) =
          p * ∑ i : Fin k, ((a / p) / p ^ i.val % p) * p ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.div_div_eq_div_mul]; ring
      rw [hmul, ih (a / p) (by rw [Nat.div_lt_iff_lt_mul hp]; rw [pow_succ] at ha; exact ha)]
      have := Nat.div_add_mod a p; omega

/-- Replacing digit `a` of `gridIdx p α` by `x < p` equals `gridIdx p (Function.update α a x)`. -/
theorem gridIdx_replace_coord {p k : ℕ} (hp : 0 < p) (α : Fin k → Fin p) (a : Fin k) (x : Fin p) :
    let step := p ^ a.val
    (gridIdx p α / (step * p)) * (step * p) + x.val * step + gridIdx p α % step =
      gridIdx p (Function.update α a x) := by
  dsimp only
  set idx := gridIdx p α
  set step := p ^ a.val
  have hstep_pos : 0 < step := Nat.pow_pos hp
  have hsp_pos : 0 < step * p := Nat.mul_pos hstep_pos hp
  have hq : idx / (step * p) = (idx / step) / p := (Nat.div_div_eq_div_mul idx step p).symm
  have hdiv_step : idx = (idx / step) * step + idx % step := by
    have := Nat.div_add_mod idx step; linarith
  have hdiv_p : idx / step = (idx / step / p) * p + (idx / step) % p := by
    have := Nat.div_add_mod (idx / step) p; linarith
  have hval_a : (idx / step) % p = (α a).val := gridIdx_div_mod hp α a
  have hbase : idx = (idx / (step * p)) * (step * p) + (α a).val * step + idx % step := by
    rw [hq]
    calc idx = (idx / step) * step + idx % step := hdiv_step
      _ = ((idx / step / p) * p + (α a).val) * step + idx % step := by rw [← hval_a, ← hdiv_p]
      _ = (idx / step / p) * (step * p) + (α a).val * step + idx % step := by ring
  have hdiff : gridIdx p (Function.update α a x) + (α a).val * step = idx + x.val * step := by
    dsimp only [idx]
    unfold gridIdx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hcongr : ∑ i ∈ Finset.univ.erase a, (Function.update α a x i).val * p ^ i.val =
        ∑ i ∈ Finset.univ.erase a, (α i).val * p ^ i.val :=
      Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [Function.update_self, hcongr]
    dsimp only [step]; ring
  omega

/-- Closed-form univariate coefficient `coeff1DNat p slice j` matching `coeff1D`. -/
@[expose] def coeff1DNat (p : ℕ) (slice : List ℕ) (j : ℕ) : ℕ :=
  if j = 0 then modUnary (slice.getD 0 0) p
  else if j = p - 1 then
    modUnary (p - modUnary slice.sum p) p
  else
    let s := ((List.range p).map fun x => modUnary (slice.getD x 0 * powModNat p x (p - 1 -
      j)) p).sum
    modUnary (p - modUnary s p) p

theorem coeff1DNat_le (p : ℕ) (slice : List ℕ) (j : ℕ) : coeff1DNat p slice j ≤ p := by
  unfold coeff1DNat
  split_ifs <;> exact modUnary_le _ _

theorem natCast_coeff1DNat {p : ℕ} [Fact p.Prime] (slice : List ℕ) (hsl : slice.length = p)
    (j : Fin p) :
    (coeff1DNat p slice j.val : ZMod p) =
      coeff1D p (fun x : ZMod p => (slice.getD x.val 0 : ZMod p)) j := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  let eqvZ : Fin p ≃ ZMod p :=
    { toFun := fun i => (i.val : ZMod p)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  have hsum_slice : ((slice.sum : ℕ) : ZMod p) = ∑ x : ZMod p, (slice.getD x.val 0 : ZMod p) := by
    have hfn : slice = List.ofFn (fun i : Fin p => slice.getD i.val 0) := by
      apply List.ext_getElem (by simp [hsl])
      intro i hi _
      simp only [List.getElem_ofFn]
      exact (List.getD_eq_getElem _ _ hi).symm
    conv_lhs => rw [hfn, List.sum_ofFn, Nat.cast_sum]
    exact Fintype.sum_equiv eqvZ _ _ fun i => by
      dsimp only [eqvZ, Equiv.coe_fn_mk]
      rw [ZMod.val_natCast_of_lt i.isLt]
  unfold coeff1DNat
  rw [coeff1D_eq]
  by_cases hj0 : j.val = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hj0), ite_eq_left_of_eq_true _ _ (eq_true hj0),
      modUnary_eq_mod hp_pos, ZMod.natCast_mod]
    simp [ZMod.val_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hj0), ite_eq_right_of_eq_false _ _ (eq_false hj0)]
    by_cases hjp : j.val = p - 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hjp), ite_eq_left_of_eq_true _ _ (eq_true hjp),
        modUnary_eq_mod hp_pos, modUnary_eq_mod hp_pos, ZMod.natCast_mod,
        Nat.cast_sub (Nat.mod_lt _ hp_pos).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub,
        hsum_slice]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hjp), ite_eq_right_of_eq_false _ _ (eq_false hjp),
        modUnary_eq_mod hp_pos, modUnary_eq_mod hp_pos, ZMod.natCast_mod,
        Nat.cast_sub (Nat.mod_lt _ hp_pos).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
      congr 1
      have hlist : ((List.range p).map fun x =>
          modUnary (slice.getD x 0 * powModNat p x (p - 1 - j.val)) p) =
          List.ofFn fun i : Fin p => modUnary (slice.getD i.val 0 * powModNat p i.val (p - 1 -
            j.val)) p := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp
      rw [hlist, List.sum_ofFn, Nat.cast_sum]
      refine Fintype.sum_equiv eqvZ _ _ fun i => ?_
      dsimp only [eqvZ, Equiv.coe_fn_mk]
      simp only [modUnary_eq_mod hp_pos, ZMod.natCast_mod, Nat.cast_mul,
        natCast_powModNat hp_pos, ZMod.val_natCast_of_lt i.isLt]

theorem computableInPolyTime_coeff1DNat :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => coeff1DNat q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary := by
  let encIn := encPair (encPair encUnary (encList encUnary)) encUnary
  have hp : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.1.1) encIn encUnary :=
    (fst _ _).comp (fst _ _)
  have hsl : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.1.2) encIn (encList encUnary) :=
    (snd _ _).comp (fst _ _)
  have hj : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.2) encIn encUnary := snd _ _
  have hbr0 := computableInPolyTime_modUnary (listGetDWithInput hsl (const 0) 0) hp
  have hsumB := binary_sum.comp
    (mapWithInput (f := fun _ x => x) hsl (unary_to_binary.comp (snd encIn encUnary)))
  have hsumMod := computableInPolyTime_modUnary_of_binary hsumB hp
  have hbr1 := computableInPolyTime_modUnary_of_binary
    (binary_sub' (unary_to_binary.comp hp) (unary_to_binary.comp hsumMod)) hp
  have hterms : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ =>
        (List.range q.1.1).map fun x =>
          modUnary (q.1.2.getD x 0 * powModNat q.1.1 x (q.1.1 - 1 - q.2)) q.1.1)
      encIn (encList encNat) := by
    refine mapWithInput (range.comp hp) ?_
    let encX := encPair encIn encUnary
    have hpX := hp.comp (fst encIn encUnary)
    have hslX := hsl.comp (fst encIn encUnary)
    have hjX := hj.comp (fst encIn encUnary)
    have hxX : ComputableInPolyTime (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => r.2) encX encUnary :=
      snd encIn encUnary
    have hexp : ComputableInPolyTime
        (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => r.1.1.1 - 1 - r.1.2) encX encUnary :=
      binary_min_unary' hpX
        (binary_sub' (binary_sub' (unary_to_binary.comp hpX) (const 1)) (unary_to_binary.comp hjX))
      |>.of_enc_eq fun r => congrArg encUnary (by
        have : r.1.1.1 - 1 - r.1.2 ≤ r.1.1.1 := by omega
        exact (Nat.min_eq_right this).symm)
    have hpow := computableInPolyTime_powModNat.comp ((hpX.prod hxX).prod hexp)
    have hval := listGetDWithInput hslX hxX 0
    have hprod := binary_mul.comp ((unary_to_binary.comp hval).prod (unary_to_binary.comp hpow))
    exact unary_to_binary.comp (computableInPolyTime_modUnary_of_binary hprod hpX)
  have hsMod := computableInPolyTime_modUnary_of_binary (binary_sum.comp hterms) hp
  have hbr2 := computableInPolyTime_modUnary_of_binary
    (binary_sub' (unary_to_binary.comp hp) (unary_to_binary.comp hsMod)) hp
  have hpSub1 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.1.1 - 1) encIn encUnary :=
    (binary_min_unary' hp (binary_sub' (unary_to_binary.comp hp) (const 1))).of_enc_eq fun q =>
      congrArg encUnary (by exact (Nat.min_eq_right (Nat.sub_le _ _)).symm)
  exact ((unary_beq hj (const 0)).ite' hbr0 ((unary_beq hj hpSub1).ite' hbr1 hbr2)).of_enc_eq
    fun q => congrArg encUnary (by unfold coeff1DNat; simp)

/-- Apply 1D monomial transform along axis `a` of a `p^k`-table (`k ≤ 6`). -/
@[expose] def transformAxisNat (p k a : ℕ) (table : List ℕ) : List ℕ :=
  let step := powCap6 p a
  let total := powCap6 p k
  (List.range total).map fun idx =>
    let hi := (idx / (step * p)) * (step * p)
    let lo := idx % step
    let j := (idx / step) % p
    let slice := (List.range p).map fun x => table.getD (hi + x * step + lo) 0
    coeff1DNat p slice j

theorem transformAxisNat_length (p k a : ℕ) (table : List ℕ) :
    (transformAxisNat p k a table).length = powCap6 p k := by
  simp [transformAxisNat]

theorem transformAxisNat_mem_le (p k a : ℕ) (table : List ℕ) :
    ∀ x ∈ transformAxisNat p k a table, x ≤ p := by
  intro x hx
  obtain ⟨idx, -, rfl⟩ := List.mem_map.mp hx
  exact coeff1DNat_le _ _ _

theorem natCast_transformAxisNat {p k : ℕ} [Fact p.Prime] (hk : k ≤ 6) (a : Fin k)
    (table : List ℕ) (α : Fin k → Fin p) :
    ((transformAxisNat p k a.val table).getD (gridIdx p α) 0 : ZMod p) =
      coeff1D p (fun x : ZMod p =>
        (table.getD (gridIdx p (Function.update α a ⟨x.val, x.val_lt⟩)) 0 : ZMod p)) (α a) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have ha6 : a.val ≤ 6 := by have := a.isLt; omega
  have hlt : gridIdx p α < powCap6 p k := by rw [powCap6_eq_pow hk]; exact gridIdx_lt hp α
  unfold transformAxisNat
  rw [List.getD_eq_getElem _ _ (by simp [hlt])]
  simp only [List.getElem_map, List.getElem_range, powCap6_eq_pow ha6, gridIdx_div_mod hp α a]
  rw [natCast_coeff1DNat _ (by simp) (α a)]
  congr 1
  funext x
  rw [List.getD_eq_getElem _ _ (by simp [x.val_lt])]
  simp only [List.getElem_map, List.getElem_range]
  rw [gridIdx_replace_coord hp α a ⟨x.val, x.val_lt⟩]

/-- Full multivariate coefficient table via axis-by-axis transform from `k - 1` down to `0`. -/
@[expose] def coeffMultiTableNat (p k : ℕ) (table : List ℕ) : List ℕ :=
  ((List.range k).reverse).foldl (fun tab a => transformAxisNat p k a tab) table

theorem natCast_coeffMultiTableNat {p k : ℕ} [Fact p.Prime] (hk : k ≤ 6)
    (table : List ℕ) (α : Fin k → Fin p) :
    ((coeffMultiTableNat p k table).getD (gridIdx p α) 0 : ZMod p) =
      coeffMulti p k (fun x : Fin k → ZMod p =>
        (table.getD (gridIdx p fun i => ⟨(x i).val, (x i).val_lt⟩) 0 : ZMod p)) α := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  -- Prove by induction on `m ≤ k` that transforming axes `k - 1, ..., k - m` evaluates `coeffMulti`
  -- on the last `m` coordinates `k - m .. k - 1`.
  have haux : ∀ (m : ℕ) (hm : m ≤ k) (β : Fin k → Fin p),
      let axes := (List.range m).map (fun j => k - 1 - j)
      ((axes.foldl (fun tab a => transformAxisNat p k a tab) table).getD (gridIdx p β) 0 : ZMod p) =
        coeffMulti p m (fun rest : Fin m → ZMod p =>
          (table.getD (gridIdx p fun i : Fin k =>
            if h : k - m ≤ i.val then ⟨(rest ⟨i.val - (k - m), by omega⟩).val,
              (rest ⟨i.val - (k - m), by omega⟩).val_lt⟩
            else β i) 0 : ZMod p))
          (fun j : Fin m => β ⟨k - m + j.val, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro _ β
      simp only [List.range_zero, List.map_nil, List.foldl_nil, coeffMulti_zero]
      congr 3
      funext i
      simp
    | succ m ih =>
      intro hmk β
      have haxes : (List.range (m + 1)).map (fun j => k - 1 - j) =
          (List.range m).map (fun j => k - 1 - j) ++ [k - 1 - m] := by
        rw [List.range_succ, List.map_append, List.map_singleton]
      dsimp only
      rw [haxes, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let a₀ : Fin k := ⟨k - 1 - m, by omega⟩
      rw [natCast_transformAxisNat hk a₀ _ β]
      have hcoef_eq :
          (fun x : ZMod p =>
            ((((List.range m).map (fun j => k - 1 - j)).foldl
              (fun tab a => transformAxisNat p k a tab) table).getD
                (gridIdx p (Function.update β a₀ ⟨x.val, x.val_lt⟩)) 0 : ZMod p)) =
          fun x0 : ZMod p =>
            coeffMulti p m (fun rest : Fin m → ZMod p =>
              (table.getD (gridIdx p fun i : Fin k =>
                if h : k - (m + 1) ≤ i.val then
                  let idx : Fin (m + 1) := ⟨i.val - (k - (m + 1)), by omega⟩
                  let v : ZMod p := Fin.cons (α := fun _ => ZMod p) x0 rest idx
                  ⟨v.val, v.val_lt⟩
                else β i) 0 : ZMod p))
              (Fin.tail fun j : Fin (m + 1) => β ⟨k - (m + 1) + j.val, by omega⟩) := by
        funext x0
        rw [ih (by omega) (Function.update β a₀ ⟨x0.val, x0.val_lt⟩)]
        have htail : (fun j : Fin m => Function.update β a₀ ⟨x0.val, x0.val_lt⟩
              ⟨k - m + j.val, by omega⟩) =
            Fin.tail (fun j : Fin (m + 1) => β ⟨k - (m + 1) + j.val, by omega⟩) := by
          funext j
          have hne : (⟨k - m + j.val, by omega⟩ : Fin k) ≠ a₀ :=
            Fin.ne_of_val_ne (by dsimp [a₀]; omega)
          rw [Function.update_of_ne hne]
          simp only [Fin.tail, Fin.val_succ]
          congr 1; apply Fin.ext; dsimp only; omega
        rw [htail]
        congr 1
        funext rest
        congr 3
        funext i
        by_cases h1 : k - m ≤ i.val
        · have h2 : k - (m + 1) ≤ i.val := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hsub : i.val - (k - (m + 1)) = (i.val - (k - m)) + 1 := by omega
          have hfin : (⟨i.val - (k - (m + 1)), by omega⟩ : Fin (m + 1)) =
              (⟨i.val - (k - m), by omega⟩ : Fin m).succ := Fin.ext hsub
          rw [hfin, Fin.cons_succ]
        · by_cases h2 : k - (m + 1) ≤ i.val
          · have hia : i = a₀ := Fin.ext (by dsimp [a₀]; omega)
            have hsub : i.val - (k - (m + 1)) = 0 := by omega
            have hfin : (⟨i.val - (k - (m + 1)), by omega⟩ : Fin (m + 1)) = 0 := Fin.ext hsub
            simp only [h1, h2, ↓reduceDIte, hfin, Fin.cons_zero]
            simp only [hia, Function.update_self]
          · have hne : i ≠ a₀ := Fin.ne_of_val_ne (by dsimp [a₀]; omega)
            simp only [h1, h2, ↓reduceDIte, Function.update_of_ne hne]
      rw [hcoef_eq]
      simp only [coeffMulti_succ, Fin.val_zero, add_zero]
      congr 1; congr 1; apply Fin.ext; dsimp [a₀]; omega
  have hrev : (List.range k).reverse = (List.range k).map (fun j => k - 1 - j) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_reverse, List.length_range] at hi
    rw [List.getElem_reverse, List.getElem_range, List.getElem_map, List.getElem_range]
    simp
  unfold coeffMultiTableNat
  rw [hrev]
  have h := haux k le_rfl α
  dsimp only at h
  rw [h]
  have hα : (fun j : Fin k => α ⟨k - k + j.val, by omega⟩) = α := by
    funext j; congr 1; apply Fin.ext; simp
  rw [hα]
  congr 1
  funext x
  congr 3
  funext i
  have h0 : k - k ≤ i.val := by omega
  simp only [h0, ↓reduceDIte]
  have hi : (⟨i.val - (k - k), by omega⟩ : Fin k) = i := Fin.ext (by simp)
  rw [hi]

/-- Closed-form extension from punctured `F^r × F*` table to `t_r = 0` (`r ≤ 5`). -/
@[expose] def extFromUnitsNat (p r : ℕ) (table : List ℕ) : List ℕ :=
  let step := powCap6 p r
  let total := step * p
  (List.range total).map fun idx =>
    let last := idx / step
    if last = 0 then
      let s := ((List.range (p - 1)).map fun i => table.getD (idx + (i + 1) * step) 0).sum
      modUnary (p - modUnary s p) p
    else modUnary (table.getD idx 0) p

theorem extFromUnitsNat_eq (p r : ℕ) (table : List ℕ) :
    extFromUnitsNat p r table =
      let step := powCap6 p r
      let total := step * p
      (List.range total).map fun idx =>
        let last := idx / step
        if last = 0 then
          let s := ((List.range (p - 1)).map fun i => table.getD (idx + (i + 1) * step) 0).sum
          modUnary (p - modUnary s p) p
        else modUnary (table.getD idx 0) p := rfl

theorem extFromUnitsNat_length (p r : ℕ) (table : List ℕ) :
    (extFromUnitsNat p r table).length = powCap6 p r * p := by
  simp [extFromUnitsNat]

theorem natCast_extFromUnitsNat {p r : ℕ} [Fact p.Prime] (hr : r ≤ 5) (table : List ℕ)
    (t : Fin (r + 1) → ZMod p) :
    ((extFromUnitsNat p r table).getD
        (gridIdx p fun i => ⟨(t i).val, (t i).val_lt⟩) 0 : ZMod p) =
      extFromUnits p r (fun u =>
        (table.getD (gridIdx p fun i => ⟨(u i).val, (u i).val_lt⟩) 0 : ZMod p)) t := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  let α : Fin (r + 1) → Fin p := fun i => ⟨(t i).val, (t i).val_lt⟩
  have hlt : gridIdx p α < powCap6 p r * p := by
    rw [powCap6_eq_pow (by omega), ← pow_succ]; exact gridIdx_lt hp_pos α
  have hlast_div : gridIdx p α / p ^ r = (t (Fin.last r)).val := by
    have h1 := gridIdx_div_mod hp_pos α (Fin.last r)
    have h2 : gridIdx p α / p ^ r < p := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hp_pos), mul_comm, ← pow_succ]
      exact gridIdx_lt hp_pos α
    rw [Fin.val_last, Nat.mod_eq_of_lt h2] at h1
    exact h1
  change ((extFromUnitsNat p r table).getD (gridIdx p α) 0 : ZMod p) = _
  unfold extFromUnitsNat
  rw [extFromUnits_apply, List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp only [List.getElem_map, List.getElem_range, powCap6_eq_pow (by omega : r ≤ 6), hlast_div]
  have h0_iff : (t (Fin.last r)).val = 0 ↔ t (Fin.last r) = 0 := by
    constructor
    · intro h; rw [← ZMod.natCast_zmod_val (t (Fin.last r)), h, Nat.cast_zero]
    · intro h; rw [h, ZMod.val_zero]
  by_cases h0 : t (Fin.last r) = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (h0_iff.mpr h0)),
      ite_eq_left_of_eq_true _ _ (eq_true h0), modUnary_eq_mod hp_pos, modUnary_eq_mod hp_pos,
      ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hp_pos).le, ZMod.natCast_self, ZMod.natCast_mod,
      zero_sub]
    congr 1
    have hfn : ((List.range (p - 1)).map fun i => table.getD (gridIdx p α + (i + 1) * p ^ r) 0) =
        List.ofFn fun i : Fin (p - 1) => table.getD (gridIdx p α + (i.val + 1) * p ^ r) 0 := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    rw [hfn, List.sum_ofFn, Nat.cast_sum]
    refine Finset.sum_bij (fun (i : Fin (p - 1)) _ => ((i.val + 1 : ℕ) : ZMod p))
      (fun i _ => Finset.mem_erase.mpr ⟨by
        intro hzero
        have := (ZMod.natCast_eq_zero_iff (i.val + 1) p).mp hzero
        have := Nat.le_of_dvd (Nat.succ_pos _) this
        omega, Finset.mem_univ _⟩)
      (fun i₁ _ i₂ _ heq => Fin.ext (by
        have h1 := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
        omega))
      (fun s hs => by
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
        have hpos : 0 < s.val := Nat.pos_of_ne_zero fun hz => hs0 (by
          rw [← ZMod.natCast_zmod_val s, hz, Nat.cast_zero])
        refine ⟨⟨s.val - 1, by have := s.val_lt; omega⟩, Finset.mem_univ _, ?_⟩
        simp only [Nat.sub_add_cancel hpos, ZMod.natCast_zmod_val])
      (fun i _ => by
        congr 2
        unfold gridIdx
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [α, Fin.val_castSucc, Fin.val_last, h0, ZMod.val_zero, zero_mul, add_zero,
          Fin.snoc_castSucc, Fin.snoc_last, ZMod.val_natCast_of_lt (by omega : i.val + 1 < p)]
        rfl)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun hv => h0 (h0_iff.mp hv)),
      ite_eq_right_of_eq_false _ _ (eq_false h0), modUnary_eq_mod hp_pos, ZMod.natCast_mod]

/-- Closed-form polynomial-time low-degree check on a punctured table (`r ≤ 5`). -/
@[expose] def checkLowDegOnPuncturedNat (p r d : ℕ) (table : List ℕ) : Bool :=
  let k := r + 1
  let extTab := extFromUnitsNat p r table
  let coeffTab := coeffMultiTableNat p k extTab
  (List.range (powCap6 p k)).all fun idx =>
    decide (((List.range k).map fun a => (idx / powCap6 p a) % p).sum ≤ d) ||
      decide (coeffTab.getD idx 0 % p = 0)

theorem checkLowDegOnPuncturedNat_iff {p r d : ℕ} [Fact p.Prime] (hr : r ≤ 5) (table : List ℕ) :
    checkLowDegOnPuncturedNat p r d table = true ↔
      IsLowDegOnPunctured p r d (fun u =>
        (table.getD (gridIdx p fun i => ⟨(u i).val, (u i).val_lt⟩) 0 : ZMod p)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hk6 : r + 1 ≤ 6 := by omega
  unfold checkLowDegOnPuncturedNat
  rw [isLowDegOnPunctured_eq_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    powCap6_eq_pow hk6]
  have hsum_deg (α : Fin (r + 1) → Fin p) :
      ((List.range (r + 1)).map fun a => (gridIdx p α / powCap6 p a) % p).sum =
        ∑ i : Fin (r + 1), (α i).val := by
    have hfn : ((List.range (r + 1)).map fun a => (gridIdx p α / powCap6 p a) % p) =
        List.ofFn fun i : Fin (r + 1) => (α i).val := by
      apply List.ext_getElem (by simp)
      intro a ha _
      simp only [List.length_map, List.length_range] at ha
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
        powCap6_eq_pow (by omega : a ≤ 6)]
      exact gridIdx_div_mod hp α ⟨a, ha⟩
    rw [hfn, List.sum_ofFn]
  have hcoeff_eq (α : Fin (r + 1) → Fin p) :
      ((coeffMultiTableNat p (r + 1) (extFromUnitsNat p r table)).getD (gridIdx p α) 0 : ZMod p) =
        coeffMulti p (r + 1) (extFromUnits p r fun u =>
          (table.getD (gridIdx p fun i => ⟨(u i).val, (u i).val_lt⟩) 0 : ZMod p)) α := by
    rw [natCast_coeffMultiTableNat hk6]
    congr 1; funext t
    exact natCast_extFromUnitsNat hr table t
  have hzero_iff (n : ℕ) : n % p = 0 ↔ (n : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hall α hdeg
    rcases hall (gridIdx p α) (gridIdx_lt hp α) with hle | hz
    · rw [hsum_deg α] at hle; omega
    · rw [← hcoeff_eq α, ← hzero_iff]; exact hz
  · intro hlow idx hidx
    let α := (gridEquiv p (r + 1) hp).symm ⟨idx, hidx⟩
    have hα_idx : gridIdx p α = idx :=
      congrArg Fin.val ((gridEquiv p (r + 1) hp).apply_symm_apply _)
    rw [← hα_idx, hsum_deg α]
    by_cases hle : (∑ i : Fin (r + 1), (α i).val) ≤ d
    · exact Or.inl hle
    · refine Or.inr ?_
      rw [hzero_iff, hcoeff_eq α]
      exact hlow α (by omega)

/-! ### Part 4: Polynomial-Time Certificates for Punctured Interpolation -/

theorem computableInPolyTime_transformAxisNat :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => transformAxisNat q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encList encUnary))
      (encList encUnary) := by
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary) (encList encUnary)
  have hp : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => q.1.1.1) encIn encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hk : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => q.1.1.2) encIn encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have ha : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => q.1.2) encIn encUnary :=
    (snd _ _).comp (fst _ _)
  have htab : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => q.2)
      encIn (encList encUnary) := snd _ _
  have htot := computableInPolyTime_powCap6.comp (hp.prod hk)
  have hstep := computableInPolyTime_powCap6.comp (hp.prod ha)
  unfold transformAxisNat
  refine mapWithInput (range.comp htot) ?_
  let encIdx := encPair encIn encUnary
  have hpI := hp.comp (fst encIn encUnary)
  have hstepI := hstep.comp (fst encIn encUnary)
  have htabI := htab.comp (fst encIn encUnary)
  have hidxI : ComputableInPolyTime (fun r : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => r.2)
      encIdx encUnary := snd encIn encUnary
  have hsp := unary_mul' hstepI hpI
  have hhiB := binary_mul.comp
    ((binary_div' (unary_to_binary.comp hidxI) (unary_to_binary.comp hsp)).prod
      (unary_to_binary.comp hsp))
  have hloB := binary_mod' (unary_to_binary.comp hidxI) (unary_to_binary.comp hstepI)
  have hj := computableInPolyTime_modUnary_of_binary
    (binary_div' (unary_to_binary.comp hidxI) (unary_to_binary.comp hstepI)) hpI
  have hslice : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
        let p := r.1.1.1.1; let step := powCap6 p r.1.1.2
        let hi := (r.2 / (step * p)) * (step * p); let lo := r.2 % step
        (List.range p).map fun x => r.1.2.getD (hi + x * step + lo) 0)
      encIdx (encList encUnary) := by
    refine mapWithInput (range.comp hpI) ?_
    let encX := encPair encIdx encUnary
    have htabX := htabI.comp (fst encIdx encUnary)
    have hlenX := (length_list encUnary).comp htabX
    have hposB := binary_add'
      (binary_add' (hhiB.comp (fst encIdx encUnary))
        (binary_mul.comp ((unary_to_binary.comp (snd encIdx encUnary)).prod
          (unary_to_binary.comp (hstepI.comp (fst encIdx encUnary))))))
      (hloB.comp (fst encIdx encUnary))
    have hposU := binary_min_unary' hlenX hposB
    exact (listGetDWithInput htabX hposU 0).of_enc_eq fun s => congrArg encUnary <| by
      dsimp only [Function.comp_apply]
      by_cases hlt : (s.1.2 / (powCap6 s.1.1.1.1.1 s.1.1.1.2 * s.1.1.1.1.1)) *
          (powCap6 s.1.1.1.1.1 s.1.1.1.2 * s.1.1.1.1.1) +
          s.2 * powCap6 s.1.1.1.1.1 s.1.1.1.2 + s.1.2 % powCap6 s.1.1.1.1.1 s.1.1.1.2 <
          s.1.1.2.length
      · rw [Nat.min_eq_right hlt.le]
      · rw [Nat.min_eq_left (Nat.le_of_not_lt hlt), List.getD_eq_default _ _ le_rfl,
          List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
  exact (computableInPolyTime_coeff1DNat.comp ((hpI.prod hslice).prod hj)).of_enc_eq fun r =>
    congrArg encUnary (by
      by_cases hp0 : r.1.1.1.1 = 0
      · simp [hp0, coeff1DNat, modUnary_eq]
      · simp [modUnary_eq_mod (Nat.pos_of_ne_zero hp0)])

theorem computableInPolyTime_coeffMultiTableNat :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List ℕ => coeffMultiTableNat q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) (encList encUnary)) (encList encUnary) := by
  let encL := encList encUnary
  let encPar := encPair encUnary encUnary
  let encIn := encPair encPar encL
  have hpar : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.1) encIn encPar := fst _ _
  have hp : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.1.1) encIn encUnary :=
    (fst _ _).comp hpar
  have hk : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.1.2) encIn encUnary :=
    (snd _ _).comp hpar
  have htab : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.2) encIn encL := snd _ _
  have hlist := (listReverse encUnary).comp (range.comp hk)
  have hstep : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × List ℕ) × ℕ => transformAxisNat r.1.1.1 r.1.1.2 r.2 r.1.2)
      (encPair (encPair encPar encL) encUnary) encL := by
    let encS := encPair (encPair encPar encL) encUnary
    have hpk := (fst encPar encL).comp (fst (encPair encPar encL) encUnary)
    have htabS := (snd encPar encL).comp (fst (encPair encPar encL) encUnary)
    have haS := snd (encPair encPar encL) encUnary
    exact computableInPolyTime_transformAxisNat.comp ((hpk.prod haS).prod htabS)
  let inv : ((ℕ × ℕ) × List ℕ) → List ℕ → List ℕ → Prop := fun q consumed tab =>
    consumed = [] ∧ tab = q.2 ∨ (tab.length = powCap6 q.1.1 q.1.2 ∧ ∀ x ∈ tab, x ≤ q.1.1)
  have hbase : ∀ q, inv q [] q.2 := fun _ => Or.inl ⟨rfl, rfl⟩
  have hpres : ∀ q consumed tab a, consumed ++ [a] <+: (List.range q.1.2).reverse →
      inv q consumed tab → inv q (consumed ++ [a]) (transformAxisNat q.1.1 q.1.2 a tab) :=
    fun _ _ _ _ _ _ => Or.inr ⟨transformAxisNat_length _ _ _ _, transformAxisNat_mem_le _ _ _ _⟩
  let sz : ((ℕ × ℕ) × List ℕ) → ℕ := fun q =>
    let L := (encIn q).length; L + L ^ 6 * (2 * L + 1)
  have hsz : PolyBounded (fun q => (encIn q).length) sz := by
    have hL : PolyBounded (fun q : (ℕ × ℕ) × List ℕ => (encIn q).length)
        (fun q => (encIn q).length) := .self
    have hL2 := hL.mul hL
    have hL6 := (hL2.mul hL2).mul hL2
    refine (hL.add (hL6.mul (((PolyBounded.const 2).mul hL).add (.const 1)))).mono fun q => ?_
    dsimp only [sz]; ring_nf; exact le_rfl
  have hbound : ∀ q consumed tab, consumed <+: (List.range q.1.2).reverse → inv q consumed tab →
      (encL tab).length ≤ sz q := by
    intro q _ tab _ hinv
    rcases hinv with ⟨_, rfl⟩ | ⟨hlen, hmem⟩
    · have h1 := length_le_encPair_right encPar encL q
      dsimp only [sz, encIn]; omega
    · have hpL : q.1.1 ≤ (encIn q).length := by
        have h1 := length_le_encPair_left encPar encL q
        have h2 := length_le_encPair_left encUnary encUnary q.1
        simp only [encUnary_apply, List.length_replicate] at h2
        exact le_trans h2 h1
      have hpow_le' : powCap6 q.1.1 q.1.2 ≤ (encIn q).length ^ 6 := by
        have hL1 : 1 ≤ (encIn q).length := by
          simp only [encIn, encPair_apply, List.length_append, length_frame]; omega
        by_cases hk6 : q.1.2 ≤ 6
        · rw [powCap6_eq_pow hk6]
          calc q.1.1 ^ q.1.2 ≤ (encIn q).length ^ q.1.2 := Nat.pow_le_pow_left hpL _
            _ ≤ (encIn q).length ^ 6 := Nat.pow_le_pow_right hL1 hk6
        · have heq : powCap6 q.1.1 q.1.2 = q.1.1 ^ 6 :=
            powCap6_of_ge_six (by omega)
          rw [heq]
          exact Nat.pow_le_pow_left hpL 6
      have hle := length_encList_le encUnary tab (b := (encIn q).length) (fun x hx => by
        simp only [encUnary_apply, List.length_replicate]; exact (hmem x hx).trans hpL)
      rw [hlen] at hle
      dsimp only [sz]
      exact (hle.trans (Nat.mul_le_mul_right _ hpow_le')).trans (Nat.le_add_left _ _)
  exact (foldlWith_spec (encA := encUnary)
    (step := fun (par : ℕ × ℕ) (tab : List ℕ) (a : ℕ) => transformAxisNat par.1 par.2 a tab)
    hpar hlist htab hstep inv hbase hpres hsz hbound).1

theorem computableInPolyTime_extFromUnitsNat :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List ℕ => extFromUnitsNat q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) (encList encUnary)) (encList encUnary) := by
  let encIn := encPair (encPair encUnary encUnary) (encList encUnary)
  have hp : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.1.1) encIn encUnary :=
    (fst _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.1.2) encIn encUnary :=
    (snd _ _).comp (fst _ _)
  have htab : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.2) encIn (encList encUnary) :=
    snd _ _
  have hstep := computableInPolyTime_powCap6.comp (hp.prod hr)
  have htot := unary_mul' hstep hp
  unfold extFromUnitsNat
  refine mapWithInput (range.comp htot) ?_
  let encIdx := encPair encIn encUnary
  have hpI := hp.comp (fst encIn encUnary)
  have hstepI := hstep.comp (fst encIn encUnary)
  have htabI := htab.comp (fst encIn encUnary)
  have hidxI : ComputableInPolyTime (fun r : ((ℕ × ℕ) × List ℕ) × ℕ => r.2) encIdx encUnary :=
    snd encIn encUnary
  have hlastB := binary_div' (unary_to_binary.comp hidxI) (unary_to_binary.comp hstepI)
  have hlast0 := decide_eq' hlastB (const 0)
  have hpSub1 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × List ℕ) × ℕ => r.1.1.1 - 1)
      encIdx encUnary :=
    (binary_min_unary' hpI (binary_sub' (unary_to_binary.comp hpI) (const 1))).of_enc_eq fun r =>
      congrArg encUnary (Nat.min_eq_right (Nat.sub_le _ _)).symm
  have hterms : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × List ℕ) × ℕ =>
        (List.range (r.1.1.1 - 1)).map fun i => r.1.2.getD (r.2 + (i +
          1) * powCap6 r.1.1.1 r.1.1.2) 0)
      encIdx (encList encNat) := by
    refine mapWithInput (range.comp hpSub1) ?_
    let encI := encPair encIdx encUnary
    have htabX := htabI.comp (fst encIdx encUnary)
    have hlenX := (length_list encUnary).comp htabX
    have hposB := binary_add'
      (unary_to_binary.comp (hidxI.comp (fst encIdx encUnary)))
      (binary_mul.comp
        ((unary_to_binary.comp (unary_add' (snd encIdx encUnary) (const 1))).prod
          (unary_to_binary.comp (hstepI.comp (fst encIdx encUnary)))))
    have hposU := binary_min_unary' hlenX hposB
    exact (unary_to_binary.comp (listGetDWithInput htabX hposU 0)).of_enc_eq fun s =>
      congrArg encNat <| by
        dsimp only [Function.comp_apply]
        by_cases hlt : s.1.2 + (s.2 + 1) * powCap6 s.1.1.1.1 s.1.1.1.2 < s.1.1.2.length
        · rw [Nat.min_eq_right hlt.le]
        · rw [Nat.min_eq_left (Nat.le_of_not_lt hlt), List.getD_eq_default _ _ le_rfl,
            List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
  have hsMod := computableInPolyTime_modUnary_of_binary (binary_sum.comp hterms) hpI
  have hbr0 := computableInPolyTime_modUnary_of_binary
    (binary_sub' (unary_to_binary.comp hpI) (unary_to_binary.comp hsMod)) hpI
  have hbr1 := computableInPolyTime_modUnary (listGetDWithInput htabI hidxI 0) hpI
  exact (hlast0.ite' hbr0 hbr1).of_enc_eq fun r => congrArg encUnary (by simp)

theorem computableInPolyTime_checkLowDegOnPuncturedNat :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => checkLowDegOnPuncturedNat q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encList encUnary)) encBool := by
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary) (encList encUnary)
  have hp : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => q.1.1.1) encIn encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hr : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => q.1.1.2) encIn encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hd : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => q.1.2) encIn encUnary :=
    (snd _ _).comp (fst _ _)
  have htab : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => q.2)
      encIn (encList encUnary) := snd _ _
  have hk := unary_add' hr (const 1)
  have hext := computableInPolyTime_extFromUnitsNat.comp ((hp.prod hr).prod htab)
  have hcoeff := computableInPolyTime_coeffMultiTableNat.comp ((hp.prod hk).prod hext)
  have htot := computableInPolyTime_powCap6.comp (hp.prod hk)
  have htest : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
        decide (((List.range (r.1.1.1.2 +
          1)).map fun a => (r.2 / powCap6 r.1.1.1.1 a) % r.1.1.1.1).sum ≤
            r.1.1.2) ||
          decide ((coeffMultiTableNat r.1.1.1.1 (r.1.1.1.2 + 1)
            (extFromUnitsNat r.1.1.1.1 r.1.1.1.2 r.1.2)).getD r.2 0 % r.1.1.1.1 = 0))
      (encPair encIn encUnary) encBool := by
    let encIdx := encPair encIn encUnary
    have hpI := hp.comp (fst encIn encUnary)
    have hkI := hk.comp (fst encIn encUnary)
    have hdI := hd.comp (fst encIn encUnary)
    have hcoeffI := hcoeff.comp (fst encIn encUnary)
    have hidxI : ComputableInPolyTime (fun r : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => r.2)
        encIdx encUnary := snd encIn encUnary
    have hdigits : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
          (List.range (r.1.1.1.2 + 1)).map fun a => (r.2 / powCap6 r.1.1.1.1 a) % r.1.1.1.1)
        encIdx (encList encNat) := by
      refine mapWithInput (range.comp hkI) ?_
      have hpA := hpI.comp (fst encIdx encUnary)
      have haA : ComputableInPolyTime (fun s : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => s.2)
          (encPair encIdx encUnary) encUnary := snd encIdx encUnary
      have hidxA := hidxI.comp (fst encIdx encUnary)
      have hstepA := computableInPolyTime_powCap6.comp (hpA.prod haA)
      exact binary_mod'
        (binary_div' (unary_to_binary.comp hidxA) (unary_to_binary.comp hstepA))
        (unary_to_binary.comp hpA)
    have hdegLe := binary_le' (binary_sum.comp hdigits) (unary_to_binary.comp hdI)
    have hval := listGetDWithInput hcoeffI hidxI 0
    have hzero := decide_eq'
      (binary_mod' (unary_to_binary.comp hval) (unary_to_binary.comp hpI)) (const 0)
    exact bool_or' hdegLe hzero
  exact allWith htest id' (range.comp htot)

end Papers.arxiv_2403_02543
