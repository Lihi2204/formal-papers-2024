module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, Wenyi Zhang, H. Vincent Poor,
   "PAC Learnability for Reliable Communication over Discrete Memoryless Channels",
   arXiv:2401.13202, https://arxiv.org/abs/2401.13202. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, Wenyi Zhang, and H. Vincent Poor,
"PAC Learnability for Reliable Communication over Discrete Memoryless Channels",
arXiv:2401.13202 (v1), https://arxiv.org/abs/2401.13202.
Original paper copyright (c) 2024 the author(s), licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2401.13202/README.md.
-/

public import Papers.arxiv_2401_13202.Techniques
public import Papers.arxiv_2401_13202.PlugIn
public import Papers.arxiv_2401_13202.VirtualSample

/-!
# Multinomial Occurrence-Count Law and Algorithm 1 for Learned LM Rate Distributions

Formalization of the multinomial occurrence-count probability law (`e:techniques.occnumbers`),
Algorithm 1 (`alg:techniques.computing`), and its instantiations for the plug-in and virtual sample
algorithms in Appendix C (`sections/techniques.tex`) of Jiakun Liu, Wenyi Zhang, and H. Vincent
Poor, *PAC Learnability for Reliable Communication over Discrete Memoryless Channels*
(`arXiv:2401.13202v1`).

Specifically, this module develops:
- The multinomial sequence-counting identity `card_filter_occurrenceNumber_eq_mul_prod_factorial`,
  the multinomial probability weight `multinomialCountWeight`, and the exact occurrence-count
  distribution `toReal_toOuterMeasure_occurrenceNumber_eq` under `n` i.i.d. draws from
  `channelJointPMF p w`.
- The constructive sequence builder `canonicalCountSeq` appending `c j` copies of `e j` for each
  `j : Fin J` (Algorithm 1, lines 69–74), together with `occurrenceNumber_canonicalCountSeq`.
- The Algorithm 1 rate-distribution accumulator `algorithm1RateMass` summing
  `multinomialCountWeight` along `algorithm1CountList` (Algorithm 1, lines 60–102), and proofs that
  it equals the exact probability law of `lmRate p w (A s)` for every count-invariant learning
  algorithm `A` (`algorithm1RateMass_eq_toReal_toOuterMeasure`,
  `toReal_toOuterMeasure_lmRate_mem_eq_sum_countVectorFinset`,
  `toReal_toOuterMeasure_lmRate_mem_eq_sum_piFinset`,
  `toReal_toOuterMeasure_lmRate_mem_eq_sum_fin`).
- Explicit instantiations of Algorithm 1 for the plug-in metric `canonicalPlugInMetric`
  ($K_{\mathrm{PI}}$) and the $\alpha$-virtual sample metric `virtualSampleMetric α`
  ($K_{\mathrm{VS}}$) (`algorithm1RateMass_canonicalPlugInMetric`,
  `algorithm1RateMass_virtualSampleMetric`).

## Main declarations

- `Papers.«arxiv-2401.13202».toReal_pi_eq_prod_pow_occurrenceNumber`,
  `Papers.«arxiv-2401.13202».card_filter_occurrenceNumber_eq_mul_prod_factorial`,
  `Papers.«arxiv-2401.13202».card_filter_occurrenceNumber_equiv_mul_prod_factorial`,
  `Papers.«arxiv-2401.13202».card_filter_occurrenceNumber_equiv_eq_div`,
  `Papers.«arxiv-2401.13202».exists_seq_occurrenceNumber_eq`.
- `Papers.«arxiv-2401.13202».canonicalCountSeq`,
  `Papers.«arxiv-2401.13202».occurrenceNumber_canonicalCountSeq`.
- `Papers.«arxiv-2401.13202».multinomialCountWeight`,
  `Papers.«arxiv-2401.13202».multinomialCountWeight_nonneg`,
  `Papers.«arxiv-2401.13202».toReal_toOuterMeasure_occurrenceNumber_eq`.
- `Papers.«arxiv-2401.13202».toReal_toOuterMeasure_lmRate_mem_eq_sum_countVectorFinset`,
  `Papers.«arxiv-2401.13202».toReal_toOuterMeasure_lmRate_mem_eq_sum_piFinset`,
  `Papers.«arxiv-2401.13202».toReal_toOuterMeasure_lmRate_mem_eq_sum_fin`.
- `Papers.«arxiv-2401.13202».algorithm1RateMass`,
  `Papers.«arxiv-2401.13202».algorithm1RateMass_eq_toReal_toOuterMeasure`,
  `Papers.«arxiv-2401.13202».algorithm1RateMass_canonicalPlugInMetric`,
  `Papers.«arxiv-2401.13202».algorithm1RateMass_virtualSampleMetric`.

## Source correspondence

In `sections/techniques.tex` (`\label{s:techniques}`):
- `\label{e:techniques.occnumbers}`:
  `toReal_pi_eq_prod_pow_occurrenceNumber`, `card_filter_occurrenceNumber_eq_mul_prod_factorial`,
  `card_filter_occurrenceNumber_equiv_mul_prod_factorial`,
  `card_filter_occurrenceNumber_equiv_eq_div`, `exists_seq_occurrenceNumber_eq`,
  `multinomialCountWeight`, `multinomialCountWeight_def`, `multinomialCountWeight_nonneg`,
  `toReal_toOuterMeasure_occurrenceNumber_eq`.
- Algorithm 1 (`\label{alg:techniques.computing}`) and its plug-in and virtual-sample applications
  (`sections/techniques.tex`, lines 198–201):
  `canonicalCountSeq`, `occurrenceNumber_canonicalCountSeq`,
  `toReal_toOuterMeasure_lmRate_mem_eq_sum_countVectorFinset`,
  `toReal_toOuterMeasure_lmRate_mem_eq_sum_piFinset`,
  `toReal_toOuterMeasure_lmRate_mem_eq_sum_fin`,
  `algorithm1RateMass`, `algorithm1RateMass_def`,
  `algorithm1RateMass_eq_toReal_toOuterMeasure`,
  `algorithm1RateMass_canonicalPlugInMetric`,
  `algorithm1RateMass_virtualSampleMetric`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Set InformationTheory

namespace Papers.arxiv_2401_13202

/-! ### Multinomial occurrence-count distribution (`e:techniques.occnumbers`) -/

section MultinomialLaw

variable {α X Y : Type*} {J n : ℕ}

private lemma toReal_toOuterMeasure_setOf_eq_sum_filter {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (P : Ω → Prop) [DecidablePred P] :
    (ν.toOuterMeasure {ω : Ω | P ω}).toReal = ∑ ω ∈ Finset.univ.filter P, (ν ω).toReal := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum fun ω _ ↦ by
      by_cases hω : P ω <;> simp [Set.indicator, hω, ν.apply_ne_top],
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : P ω <;> simp [Set.indicator, hω]

/-- The point mass of an i.i.d. sequence `s : Fin n → α` under `PMF.pi (fun _ : Fin n ↦ μ)`
factors over the alphabet `α` as $\prod_{a \in \alpha} \mu(a)^{N(a \mid s)}$. -/
theorem toReal_pi_eq_prod_pow_occurrenceNumber [Fintype α] [DecidableEq α]
    (μ : PMF α) (s : Fin n → α) :
    ((PMF.pi fun _ : Fin n ↦ μ) s).toReal = ∏ a : α, (μ a).toReal ^ occurrenceNumber a s := by
  rw [PMF.pi_apply, ENNReal.toReal_prod,
    ← Finset.prod_fiberwise_of_maps_to (g := s) (fun i _ ↦ Finset.mem_univ (s i))]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hcongr : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ s i = a), (μ (s i)).toReal) =
      ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ s i = a), (μ a).toReal :=
    Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, Finset.prod_const, ← occurrenceNumber_def]

private lemma occurrenceNumber_cons [DecidableEq α] (a x : α) (t : Fin n → α) :
    occurrenceNumber a (Fin.cons x t) = (if x = a then 1 else 0) + occurrenceNumber a t := by
  rw [occurrenceNumber_eq_sum_ite, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, ← occurrenceNumber_eq_sum_ite]

/-- **Multinomial sequence-counting identity**: on a finite alphabet `α`, for every count function
`c : α → ℕ` with `∑ a : α, c a = n`, the number of sequences `s : Fin n → α` satisfying
`∀ a : α, occurrenceNumber a s = c a` multiplied by `∏ a : α, (c a)!` equals `n!`. -/
theorem card_filter_occurrenceNumber_eq_mul_prod_factorial [Fintype α] [DecidableEq α] :
    ∀ (n : ℕ) {c : α → ℕ}, (∑ a : α, c a = n) →
      (Finset.univ.filter fun s : Fin n → α ↦ ∀ a : α, occurrenceNumber a s = c a).card *
        (∏ a : α, Nat.factorial (c a)) = Nat.factorial n := by
  intro n; induction n with
  | zero =>
    intro c hc
    have hc0 : ∀ a : α, c a = 0 := fun a ↦ (Finset.sum_eq_zero_iff.mp hc) a (Finset.mem_univ a)
    have hfilter : (Finset.univ.filter fun s : Fin 0 → α ↦ ∀ a : α, occurrenceNumber a s = c a) =
        Finset.univ := by ext s; simp [hc0, occurrenceNumber_def]
    have hprod : (∏ a : α, Nat.factorial (c a)) = 1 :=
      Finset.prod_eq_one fun a _ ↦ by simp [hc0 a]
    rw [hfilter, hprod, mul_one, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
      Nat.factorial_zero]
  | succ n ih =>
    intro c hc
    let S (m : ℕ) (d : α → ℕ) : Finset (Fin m → α) :=
      Finset.univ.filter fun s : Fin m → α ↦ ∀ a : α, occurrenceNumber a s = d a
    change (S (n + 1) c).card * (∏ a : α, Nat.factorial (c a)) = Nat.factorial (n + 1)
    have hfiber : (S (n + 1) c).card =
        ∑ x : α, ((S (n + 1) c).filter fun s : Fin (n + 1) → α ↦ s 0 = x).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun s : Fin (n + 1) → α ↦ s 0)
        (fun s _ ↦ Finset.mem_univ (s 0))]
    rw [hfiber, Finset.sum_mul]; conv_rhs => rw [Nat.factorial_succ, ← hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases Nat.eq_zero_or_pos (c x) with hcx0 | hcx_pos
    · have hempty : ((S (n + 1) c).filter fun s : Fin (n + 1) → α ↦ s 0 = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro s hs hs0
        have hocc := (Finset.mem_filter.mp hs).2 x
        rw [hcx0, occurrenceNumber_eq_zero_iff] at hocc; exact hocc 0 hs0
      rw [hempty, Finset.card_empty, zero_mul, hcx0, zero_mul]
    · let c' : α → ℕ := Function.update c x (c x - 1)
      have hbij :
          ((S (n + 1) c).filter fun s : Fin (n + 1) → α ↦ s 0 = x).card = (S n c').card := by
        symm
        refine Finset.card_bij (fun (t : Fin n → α) _ ↦ Fin.cons x t) ?_
          (fun _ _ _ _ hcons ↦ by simpa using congrArg Fin.tail hcons) ?_
        · intro t ht
          have ht_occ := (Finset.mem_filter.mp ht).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          intro a; rw [occurrenceNumber_cons, ht_occ a]; dsimp [c']
          by_cases hax : a = x
          · subst hax; simp only [ite_true, Function.update_self]; omega
          · simp [hax, Ne.symm hax]
        · intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsS, hs0⟩
          have hs_occ := (Finset.mem_filter.mp hsS).2
          refine ⟨Fin.tail s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by rw [← hs0, Fin.cons_self_tail]⟩
          intro a
          have hcons_s : Fin.cons x (Fin.tail s) = s := by rw [← hs0, Fin.cons_self_tail]
          have ha := hs_occ a
          rw [← hcons_s, occurrenceNumber_cons] at ha; dsimp [c']
          by_cases hax : a = x
          · subst hax; simp only [ite_true] at ha; rw [Function.update_self]; omega
          · simp only [Ne.symm hax, ite_false, zero_add] at ha
            rw [Function.update_of_ne hax, ha]
      have hc'_sum : ∑ a : α, c' a = n := by
        have h1 := (Finset.add_sum_erase Finset.univ c (Finset.mem_univ x)).symm
        have h2 := (Finset.add_sum_erase Finset.univ c' (Finset.mem_univ x)).symm
        have herase : (∑ a ∈ Finset.univ.erase x, c' a) = ∑ a ∈ Finset.univ.erase x, c a :=
          Finset.sum_congr rfl fun a ha ↦ by
            dsimp [c']; rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
        have hcx' : c' x = c x - 1 := Function.update_self x (c x - 1) c
        rw [hc] at h1; omega
      have hprod_fact :
          (∏ a : α, Nat.factorial (c a)) = c x * ∏ a : α, Nat.factorial (c' a) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ Nat.factorial (c a)) (Finset.mem_univ x),
          ← Finset.mul_prod_erase Finset.univ (fun a ↦ Nat.factorial (c' a)) (Finset.mem_univ x)]
        have herase : (∏ a ∈ Finset.univ.erase x, Nat.factorial (c a)) =
            ∏ a ∈ Finset.univ.erase x, Nat.factorial (c' a) :=
          Finset.prod_congr rfl fun a ha ↦ by
            dsimp [c']; rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
        have hcx' : c' x = c x - 1 := Function.update_self x (c x - 1) c
        rw [herase, hcx', ← mul_assoc, Nat.mul_factorial_pred hcx_pos.ne']
      rw [hbij, hprod_fact, ← mul_assoc, mul_comm (S n c').card (c x), mul_assoc, ih hc'_sum]

/-- For an equivalence `e : Fin J ≃ α` and a count vector `c ∈ countVectorSet J n`, the number of
sequences `s : Fin n → α` satisfying `∀ j : Fin J, occurrenceNumber (e j) s = c j` multiplied by
`∏ j : Fin J, (c j)!` equals `n!`. -/
theorem card_filter_occurrenceNumber_equiv_mul_prod_factorial [Fintype α] [DecidableEq α]
    (e : Fin J ≃ α) {c : Fin J → ℕ} (hc : c ∈ countVectorSet J n) :
    (Finset.univ.filter fun s : Fin n → α ↦ ∀ j : Fin J, occurrenceNumber (e j) s = c j).card *
      (∏ j : Fin J, Nat.factorial (c j)) = Nat.factorial n := by
  let cα : α → ℕ := fun a ↦ c (e.symm a)
  have hcα_sum : ∑ a : α, cα a = n := by
    dsimp [cα]; rw [e.symm.sum_comp c, mem_countVectorSet_iff.mp hc]
  have hfilter :
      (Finset.univ.filter fun s : Fin n → α ↦ ∀ j : Fin J, occurrenceNumber (e j) s = c j) =
        Finset.univ.filter fun s : Fin n → α ↦ ∀ a : α, occurrenceNumber a s = cα a := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cα]
    exact ⟨fun h a ↦ by simpa using h (e.symm a), fun h j ↦ by simpa using h (e j)⟩
  have hprod : (∏ j : Fin J, Nat.factorial (c j)) = ∏ a : α, Nat.factorial (cα a) :=
    (e.symm.prod_comp (fun j : Fin J ↦ Nat.factorial (c j))).symm
  rw [hfilter, hprod]
  exact card_filter_occurrenceNumber_eq_mul_prod_factorial n hcα_sum

/-- Real-valued multinomial count formula for the number of sequences `s : Fin n → α` with
prescribed occurrence counts `c ∈ countVectorSet J n` under `e : Fin J ≃ α`. -/
theorem card_filter_occurrenceNumber_equiv_eq_div [Fintype α] [DecidableEq α]
    (e : Fin J ≃ α) {c : Fin J → ℕ} (hc : c ∈ countVectorSet J n) :
    ((Finset.univ.filter fun s : Fin n → α ↦
        ∀ j : Fin J, occurrenceNumber (e j) s = c j).card : ℝ) =
      (Nat.factorial n : ℝ) / ∏ j : Fin J, (Nat.factorial (c j) : ℝ) := by
  have hprod_ne : (∏ j : Fin J, (Nat.factorial (c j) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c j))
  rw [eq_div_iff hprod_ne]
  exact_mod_cast card_filter_occurrenceNumber_equiv_mul_prod_factorial e hc

/-- For every equivalence `e : Fin J ≃ α` and count vector `c ∈ countVectorSet J n`, there exists a
sequence `s : Fin n → α` whose symbol occurrence counts match `c` (`occurrenceNumber (e j) s = c j`
for all `j : Fin J`). -/
theorem exists_seq_occurrenceNumber_eq [DecidableEq α]
    (e : Fin J ≃ α) {c : Fin J → ℕ} (hc : c ∈ countVectorSet J n) :
    ∃ s : Fin n → α, ∀ j : Fin J, occurrenceNumber (e j) s = c j := by
  let _ : Fintype α := Fintype.ofEquiv (Fin J) e
  have hnat := card_filter_occurrenceNumber_equiv_mul_prod_factorial e hc
  have hcard_pos : 0 < (Finset.univ.filter fun s : Fin n → α ↦
      ∀ j : Fin J, occurrenceNumber (e j) s = c j).card := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, zero_mul] at hnat
    exact Nat.factorial_ne_zero n hnat.symm
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨s, (Finset.mem_filter.mp hs).2⟩

/-- Constructive canonical sequence built in lines 69–74 of Algorithm 1: concatenates `c j` copies
of `e j` for `j = 0, 1, ..., J - 1`. -/
def canonicalCountSeq (e : Fin J ≃ α) {c : Fin J → ℕ} (hc : c ∈ countVectorSet J n) :
    Fin n → α :=
  let L : List α := (List.finRange J).flatMap fun j : Fin J ↦ List.replicate (c j) (e j)
  have hlen : L.length = n := by
    dsimp [L]
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    exact (Fin.sum_univ_def c).symm.trans (mem_countVectorSet_iff.mp hc)
  fun i : Fin n ↦ L.get (i.cast hlen.symm)

/-- The canonical sequence `canonicalCountSeq e hc` built in Algorithm 1 has exact occurrence count
`c j` for every symbol `e j`. -/
theorem occurrenceNumber_canonicalCountSeq [DecidableEq α] (e : Fin J ≃ α) {c : Fin J → ℕ}
    (hc : c ∈ countVectorSet J n) (j : Fin J) :
    occurrenceNumber (e j) (canonicalCountSeq e hc) = c j := by
  classical
  let L : List α := (List.finRange J).flatMap fun k : Fin J ↦ List.replicate (c k) (e k)
  have hlen : L.length = n := by
    dsimp [L]
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    exact (Fin.sum_univ_def c).symm.trans (mem_countVectorSet_iff.mp hc)
  have hcount : L.count (e j) = c j := by
    dsimp [L]
    rw [List.count_flatMap]
    have hcomp : (List.count (e j) ∘ fun k : Fin J ↦ List.replicate (c k) (e k)) =
        fun k : Fin J ↦ if k = j then c k else 0 := by
      funext k
      simp only [Function.comp_apply, List.count_replicate]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hne : e k ≠ e j := fun h ↦ hkj (e.injective h)
        simp [hkj, hne]
    rw [hcomp, ← Fin.sum_univ_def, Finset.sum_ite_eq' Finset.univ j c]
    simp
  rw [← hcount, occurrenceNumber_def]
  have hofFn : List.ofFn (fun i : Fin n ↦ L.get (i.cast hlen.symm)) = L := by
    refine List.ext_get (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    simp
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ canonicalCountSeq e hc i = e j).card =
        (List.ofFn (canonicalCountSeq e hc)).count (e j) := by
    rw [List.count_ofFn]
  rw [hcard]
  exact congrArg (List.count (e j)) hofFn

/-- Multinomial probability weight
$$\frac{n!}{\prod_{j = 0}^{J - 1} c_j!}
  \prod_{j = 0}^{J - 1} p(a_j)^{c_j} w(b_j \mid a_j)^{c_j}$$
assigned by an input distribution `p : PMF X`, discrete channel `w : DiscreteChannel X Y`, and
alphabet enumeration `e : Fin J ≃ X × Y` (`e:techniques.alphabet`) to a count vector
`c : Fin J → ℕ`. -/
def multinomialCountWeight (p : PMF X) (w : DiscreteChannel X Y) (e : Fin J ≃ X × Y) (n : ℕ)
    (c : Fin J → ℕ) : ℝ :=
  ((Nat.factorial n : ℝ) / ∏ j : Fin J, (Nat.factorial (c j) : ℝ)) *
    ∏ j : Fin J, (p (e j).1).toReal ^ (c j) * (w (e j).1 (e j).2).toReal ^ (c j)

/-- Definitional unfolding of `multinomialCountWeight`. -/
lemma multinomialCountWeight_def (p : PMF X) (w : DiscreteChannel X Y) (e : Fin J ≃ X × Y) (n : ℕ)
    (c : Fin J → ℕ) :
    multinomialCountWeight p w e n c =
      ((Nat.factorial n : ℝ) / ∏ j : Fin J, (Nat.factorial (c j) : ℝ)) *
        ∏ j : Fin J, (p (e j).1).toReal ^ (c j) * (w (e j).1 (e j).2).toReal ^ (c j) := rfl

/-- `multinomialCountWeight p w e n c` is always nonnegative. -/
theorem multinomialCountWeight_nonneg (p : PMF X) (w : DiscreteChannel X Y) (e : Fin J ≃ X × Y)
    (n : ℕ) (c : Fin J → ℕ) :
    0 ≤ multinomialCountWeight p w e n c := by
  rw [multinomialCountWeight_def]
  refine mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
    (Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg ENNReal.toReal_nonneg _) (pow_nonneg ENNReal.toReal_nonneg _))

/-- **Multinomial occurrence-count probability law** (`e:techniques.occnumbers`):
for any input distribution `p : PMF X`, discrete memoryless channel `w : DiscreteChannel X Y`,
alphabet enumeration `e : Fin J ≃ X × Y`, and count vector `c ∈ countVectorSet J n`, the
probability under `n` i.i.d. draws from `channelJointPMF p w` that the empirical occurrence counts
equal `c` is `multinomialCountWeight p w e n c`. -/
theorem toReal_toOuterMeasure_occurrenceNumber_eq [DecidableEq X] [DecidableEq Y]
    (p : PMF X) (w : DiscreteChannel X Y)
    (e : Fin J ≃ X × Y) {c : Fin J → ℕ} (hc : c ∈ countVectorSet J n) :
    ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
      {s : Fin n → X × Y | ∀ j : Fin J, occurrenceNumber (e j) s = c j}).toReal =
    multinomialCountWeight p w e n c := by
  classical
  let _ : Fintype (X × Y) := Fintype.ofEquiv (Fin J) e
  rw [toReal_toOuterMeasure_setOf_eq_sum_filter]
  have hpoint : ∀ s ∈ Finset.univ.filter
      (fun s : Fin n → X × Y ↦ ∀ j : Fin J, occurrenceNumber (e j) s = c j),
      ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w) s).toReal =
        ∏ j : Fin J, (p (e j).1).toReal ^ (c j) * (w (e j).1 (e j).2).toReal ^ (c j) := by
    intro s hs
    have hs_occ := (Finset.mem_filter.mp hs).2
    rw [toReal_pi_eq_prod_pow_occurrenceNumber, ← e.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hs_occ j, channelJointPMF_apply_prod, ENNReal.toReal_mul, mul_pow]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_const, nsmul_eq_mul,
    card_filter_occurrenceNumber_equiv_eq_div e hc, multinomialCountWeight_def]

end MultinomialLaw

/-! ### Algorithm 1 for computing the LM rate distribution (`alg:techniques.computing`) -/

section Algorithm1

variable {X Y : Type*} {J n : ℕ}

/-- **Correctness of Algorithm 1 for computing the LM rate distribution**
(`alg:techniques.computing`): if a learning algorithm `A : (Fin n → X × Y) → (X × Y → ℝ)` depends
on a training sample `s` only through its symbol occurrence counts `occurrenceNumber z s`, and
`rep : (Fin J → ℕ) → (Fin n → X × Y)` assigns to each `c ∈ countVectorSet J n` a canonical sample
`rep c` with `∀ j : Fin J, occurrenceNumber (e j) (rep c) = c j`, then for every rate set
`R : Set ℝ`, the probability that `lmRate p w (A s) ∈ R` under `n` i.i.d. draws from
`channelJointPMF p w` is the sum of `multinomialCountWeight p w e n c` over all
`c ∈ countVectorFinset J n` satisfying `lmRate p w (A (rep c)) ∈ R`. -/
theorem toReal_toOuterMeasure_lmRate_mem_eq_sum_countVectorFinset
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : PMF X) (w : DiscreteChannel X Y) (e : Fin J ≃ X × Y)
    (A : (Fin n → X × Y) → (X × Y → ℝ))
    (hA : ∀ s₁ s₂ : Fin n → X × Y,
      (∀ z : X × Y, occurrenceNumber z s₁ = occurrenceNumber z s₂) → A s₁ = A s₂)
    (rep : (Fin J → ℕ) → (Fin n → X × Y))
    (hrep : ∀ c ∈ countVectorSet J n, ∀ j : Fin J, occurrenceNumber (e j) (rep c) = c j)
    (R : Set ℝ) :
    ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
      {s : Fin n → X × Y | lmRate p w (A s) ∈ R}).toReal =
      by
        classical
        exact ∑ c ∈ (countVectorFinset J n).filter
            (fun c : Fin J → ℕ ↦ lmRate p w (A (rep c)) ∈ R),
          multinomialCountWeight p w e n c := by
  classical
  rw [toReal_toOuterMeasure_setOf_eq_sum_filter]
  let countOf : (Fin n → X × Y) → (Fin J → ℕ) := fun s j ↦ occurrenceNumber (e j) s
  have hcountOf_mem : ∀ s : Fin n → X × Y, countOf s ∈ countVectorSet J n := fun s ↦ by
    rw [mem_countVectorSet_iff]; dsimp [countOf]
    rw [e.sum_comp (fun z : X × Y ↦ occurrenceNumber z s), sum_occurrenceNumber_eq]
  have hA_eq_rep : ∀ s : Fin n → X × Y, A s = A (rep (countOf s)) := fun s ↦
    hA s (rep (countOf s)) fun z ↦ by
      simpa [countOf] using (hrep (countOf s) (hcountOf_mem s) (e.symm z)).symm
  have hmaps : ∀ s ∈ Finset.univ.filter (fun s : Fin n → X × Y ↦ lmRate p w (A s) ∈ R),
      countOf s ∈ (countVectorFinset J n).filter
        (fun c : Fin J → ℕ ↦ lmRate p w (A (rep c)) ∈ R) := fun s hs ↦ by
    have hsR : lmRate p w (A s) ∈ R := (Finset.mem_filter.mp hs).2
    rw [hA_eq_rep s] at hsR
    exact Finset.mem_filter.mpr ⟨mem_countVectorFinset_iff.mpr (hcountOf_mem s), hsR⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rcases Finset.mem_filter.mp hc with ⟨hc_mem, hcR⟩
  have hc_set : c ∈ countVectorSet J n := mem_countVectorFinset_iff.mp hc_mem
  have hfiber : (Finset.univ.filter (fun s : Fin n → X × Y ↦ lmRate p w (A s) ∈ R)).filter
        (fun s : Fin n → X × Y ↦ countOf s = c) =
      Finset.univ.filter (fun s : Fin n → X × Y ↦ ∀ j : Fin J, occurrenceNumber (e j) s = c j) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, countOf]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rw [hA_eq_rep s, show countOf s = c from funext h]; exact hcR
  rw [hfiber, ← toReal_toOuterMeasure_setOf_eq_sum_filter,
    toReal_toOuterMeasure_occurrenceNumber_eq p w e hc_set]

/-- Reformulation of Algorithm 1's rate-distribution formula as a sum over bounded count vectors
`c ∈ Fintype.piFinset (fun _ : Fin J ↦ Finset.Iic n)` satisfying
`(∑ j : Fin J, c j = n) ∧ lmRate p w (A (rep c)) ∈ R`. -/
theorem toReal_toOuterMeasure_lmRate_mem_eq_sum_piFinset
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : PMF X) (w : DiscreteChannel X Y) (e : Fin J ≃ X × Y)
    (A : (Fin n → X × Y) → (X × Y → ℝ))
    (hA : ∀ s₁ s₂ : Fin n → X × Y,
      (∀ z : X × Y, occurrenceNumber z s₁ = occurrenceNumber z s₂) → A s₁ = A s₂)
    (rep : (Fin J → ℕ) → (Fin n → X × Y))
    (hrep : ∀ c ∈ countVectorSet J n, ∀ j : Fin J, occurrenceNumber (e j) (rep c) = c j)
    (R : Set ℝ) :
    ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
      {s : Fin n → X × Y | lmRate p w (A s) ∈ R}).toReal =
      by
        classical
        exact ∑ c ∈ (Fintype.piFinset fun _ : Fin J ↦ Finset.Iic n).filter
            (fun c : Fin J → ℕ ↦ (∑ j : Fin J, c j = n) ∧ lmRate p w (A (rep c)) ∈ R),
          multinomialCountWeight p w e n c := by
  classical
  rw [toReal_toOuterMeasure_lmRate_mem_eq_sum_countVectorFinset p w e A hA rep hrep R,
    countVectorFinset_def, Finset.filter_filter]

/-- Reformulation of Algorithm 1's rate-distribution formula as a sum over bounded count vectors
`c : Fin J → Fin (n + 1)` in `Finset.univ`. -/
theorem toReal_toOuterMeasure_lmRate_mem_eq_sum_fin
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : PMF X) (w : DiscreteChannel X Y) (e : Fin J ≃ X × Y)
    (A : (Fin n → X × Y) → (X × Y → ℝ))
    (hA : ∀ s₁ s₂ : Fin n → X × Y,
      (∀ z : X × Y, occurrenceNumber z s₁ = occurrenceNumber z s₂) → A s₁ = A s₂)
    (rep : (Fin J → ℕ) → (Fin n → X × Y))
    (hrep : ∀ c ∈ countVectorSet J n, ∀ j : Fin J, occurrenceNumber (e j) (rep c) = c j)
    (R : Set ℝ) :
    ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
      {s : Fin n → X × Y | lmRate p w (A s) ∈ R}).toReal =
      by
        classical
        exact ∑ c ∈ Finset.univ.filter
            (fun c : Fin J → Fin (n + 1) ↦
              (∑ j : Fin J, (c j : ℕ) = n) ∧
                lmRate p w (A (rep (fun j ↦ (c j : ℕ)))) ∈ R),
          multinomialCountWeight p w e n (fun j ↦ (c j : ℕ)) := by
  classical
  rw [toReal_toOuterMeasure_lmRate_mem_eq_sum_countVectorFinset p w e A hA rep hrep R]
  symm
  refine Finset.sum_bij (fun (c : Fin J → Fin (n + 1)) _ ↦ fun j : Fin J ↦ (c j : ℕ)) ?_
    (fun _ _ _ _ h ↦ funext fun j ↦ Fin.ext (congrFun h j)) ?_ (fun _ _ ↦ rfl)
  · intro c hc
    rcases (Finset.mem_filter.mp hc).2 with ⟨hsum, hR⟩
    exact Finset.mem_filter.mpr ⟨mem_countVectorFinset_iff.mpr hsum, hR⟩
  · intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc_mem, hR⟩
    have hsum : ∑ j : Fin J, c j = n := mem_countVectorFinset_iff.mp hc_mem
    have hle : ∀ j : Fin J, c j < n + 1 := fun j ↦
      Nat.lt_succ_of_le (le_of_mem_countVectorSet hsum j)
    exact ⟨fun j ↦ ⟨c j, hle j⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum, hR⟩, rfl⟩

/-- **PMF accumulator computed by Algorithm 1 (`alg:techniques.computing`, lines 60–102)**:
traverses `algorithm1CountList hJ n` from `minCountVector J n` to `maxCountVector J n`, constructs
the canonical sequence `canonicalCountSeq e hc` at each count vector `c`, evaluates `lmRate` on
`A s`, and accumulates `multinomialCountWeight p w e n c` into `q(r)` for every `r : ℝ`. -/
def algorithm1RateMass [Fintype X] [Fintype Y] (p : PMF X) (w : DiscreteChannel X Y)
    (e : Fin J ≃ X × Y) (hJ : 0 < J) (n : ℕ) (A : (Fin n → X × Y) → (X × Y → ℝ)) (r : ℝ) : ℝ :=
  by
    classical
    exact ((algorithm1CountList hJ n).attach.map fun ⟨c, hc⟩ ↦
      if lmRate p w (A (canonicalCountSeq e ((mem_algorithm1CountList_iff hJ n).mp hc))) = r then
        multinomialCountWeight p w e n c
      else 0).sum

/-- Definitional unfolding of `algorithm1RateMass`. -/
lemma algorithm1RateMass_def [Fintype X] [Fintype Y] (p : PMF X) (w : DiscreteChannel X Y)
    (e : Fin J ≃ X × Y) (hJ : 0 < J) (n : ℕ) (A : (Fin n → X × Y) → (X × Y → ℝ)) (r : ℝ) :
    algorithm1RateMass p w e hJ n A r =
      by
        classical
        exact ((algorithm1CountList hJ n).attach.map fun ⟨c, hc⟩ ↦
          if lmRate p w
              (A (canonicalCountSeq e ((mem_algorithm1CountList_iff hJ n).mp hc))) = r then
            multinomialCountWeight p w e n c
          else 0).sum := rfl

/-- **Exact PMF correctness of Algorithm 1 (`alg:techniques.computing`)**: for every count-invariant
learning algorithm `A` and every rate `r : ℝ`, the value `algorithm1RateMass p w e hJ n A r`
computed by traversing `algorithm1CountList hJ n` equals the exact probability
$\Pr(\mathrm{lmRate}(p, w, A(S)) = r)$ under $S \sim (p \times w)^n$. -/
theorem algorithm1RateMass_eq_toReal_toOuterMeasure
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : PMF X) (w : DiscreteChannel X Y) (e : Fin J ≃ X × Y) (hJ : 0 < J)
    (A : (Fin n → X × Y) → (X × Y → ℝ))
    (hA : ∀ s₁ s₂ : Fin n → X × Y,
      (∀ z : X × Y, occurrenceNumber z s₁ = occurrenceNumber z s₂) → A s₁ = A s₂)
    (r : ℝ) :
    algorithm1RateMass p w e hJ n A r =
      ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
        {s : Fin n → X × Y | lmRate p w (A s) = r}).toReal := by
  classical
  let rep : (Fin J → ℕ) → (Fin n → X × Y) := fun c ↦
    if hc : ∑ j : Fin J, c j = n then canonicalCountSeq e (mem_countVectorSet_iff.mpr hc)
    else fun _ ↦ e ⟨0, hJ⟩
  have hrep : ∀ c ∈ countVectorSet J n, ∀ j : Fin J,
      occurrenceNumber (e j) (rep c) = c j := fun c hc j ↦ by
    have hsum : ∑ j : Fin J, c j = n := mem_countVectorSet_iff.mp hc
    dsimp only [rep]
    rw [dite_eq_left hsum]
    exact occurrenceNumber_canonicalCountSeq e hc j
  have hmain := toReal_toOuterMeasure_lmRate_mem_eq_sum_countVectorFinset p w e A hA rep hrep {r}
  simp only [Set.mem_singleton_iff] at hmain
  rw [hmain, algorithm1RateMass_def, ← toFinset_algorithm1CountList hJ n,
    Finset.sum_filter, List.sum_toFinset _ (algorithm1CountList_nodup hJ n)]
  congr 1
  have hmap :
      ((algorithm1CountList hJ n).map fun c ↦
          if lmRate p w (A (rep c)) = r then multinomialCountWeight p w e n c else 0) =
        ((algorithm1CountList hJ n).attach.map fun x ↦
          if lmRate p w (A (rep x.1)) = r then multinomialCountWeight p w e n x.1 else 0) := by
    simp
  rw [hmap]
  refine List.map_congr_left fun ⟨c, hc⟩ _ ↦ ?_
  have hc_set : c ∈ countVectorSet J n := (mem_algorithm1CountList_iff hJ n).mp hc
  have hsum : ∑ j : Fin J, c j = n := mem_countVectorSet_iff.mp hc_set
  have hrep_eq : rep c = canonicalCountSeq e hc_set := by
    dsimp only [rep]; rw [dite_eq_left hsum]
  dsimp only
  rw [hrep_eq]

/-- **Instantiation of Algorithm 1 on the plug-in algorithm (`sections/techniques.tex`,
lines 198–200)**: inputting `canonicalPlugInMetric` ($K_{\mathrm{PI}}$) to Algorithm 1 outputs the
exact PMF of `lmRate p w (canonicalPlugInMetric s)`. -/
theorem algorithm1RateMass_canonicalPlugInMetric
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : PMF X) (w : DiscreteChannel X Y) (e : Fin J ≃ X × Y) (hJ : 0 < J) (n : ℕ) (r : ℝ) :
    algorithm1RateMass p w e hJ n (canonicalPlugInMetric (X := X) (Y := Y) (n := n)) r =
      ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
        {s : Fin n → X × Y | lmRate p w (canonicalPlugInMetric s) = r}).toReal :=
  algorithm1RateMass_eq_toReal_toOuterMeasure p w e hJ canonicalPlugInMetric
    (fun _ _ h ↦ canonicalPlugInMetric_eq_of_occurrenceNumber_eq h) r

/-- **Instantiation of Algorithm 1 on the $\alpha$-virtual sample algorithm
(`sections/techniques.tex`, lines 198–201)**: inputting `virtualSampleMetric α` ($K_{\mathrm{VS}}$)
to Algorithm 1 outputs the exact PMF of `lmRate p w (virtualSampleMetric α s)`. -/
theorem algorithm1RateMass_virtualSampleMetric
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : PMF X) (w : DiscreteChannel X Y) (e : Fin J ≃ X × Y) (hJ : 0 < J) (α : ℝ) (n : ℕ)
    (r : ℝ) :
    algorithm1RateMass p w e hJ n (virtualSampleMetric (X := X) (Y := Y) (n := n) α) r =
      ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
        {s : Fin n → X × Y | lmRate p w (virtualSampleMetric α s) = r}).toReal :=
  algorithm1RateMass_eq_toReal_toOuterMeasure p w e hJ (virtualSampleMetric α)
    (fun _ _ h ↦ virtualSampleMetric_eq_of_occurrenceNumber_eq α h) r

end Algorithm1

end Papers.arxiv_2401_13202

end
