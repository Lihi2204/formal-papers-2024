module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Stevens, Emily Wenger, Cathy Li,
   Niklas Nolte, Eshika Saxena, François Charton, Kristin Lauter, "Salsa Fresca: Angular
   Embeddings and Pre-Training for ML Attacks on Learning With Errors", arXiv:2402.01082,
   https://arxiv.org/abs/2402.01082. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2402_01082.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinguishers, Residual Variance, NoMod, and Moduli Primality (`arXiv:2402.01082`)

This module formalizes the secret-recovery criteria, `NoMod` wrap-around metric, and Appendix B
prime moduli from *Salsa Fresca* (`arXiv:2402.01082`):

- **Single-bit and ternary two-bit distinguishers** (`main.tex:270-278`): exact noiseless output
  differences under single-coordinate perturbation `a' - a` and paired shifts `a + K uᵢ` vs.
  `a + K uⱼ`, plus recovery of any ternary secret up to global sign `±s` (`2` candidates) from its
  support and pairwise equality relation.
- **Residual verification and uniform variance** (`main.tex:280`): exact residual `e` for a
  correct guess `s* = s`; exact uniformity on `ZMod q` for any wrong guess `s* ≠ s` over a prime
  modulus `q` and uniform `a`; and exact mean `0` and variance `(q² - 1) / 12` (giving standard
  deviation `√((q² - 1) / 12) < q / √12`) of centered uniform residues for odd `q`.
- **`NoMod` zero-wrap-around equivalence** (`main.tex:283, 1116`): for any LWE relation
  `b ≡ a ⬝ᵥ s + e (mod q)` with centered error `2 * |e| < q`, `IsNoModPair q a b s` holds if and
  only if the integer sum `∑ (aᵢ).valMinAbs * sᵢ + e` equals `b.valMinAbs` with zero modular
  wrap-around, together with a concrete witness illustrating the edge difference between checking
  `a ⬝ᵥ s` alone (`main.tex:283`) versus `a ⬝ᵥ s + e` (`main.tex:1116`).
- **Certified primality of the Appendix B moduli** (`main.tex:743`): `Nat.Prime` proofs via
  `lucas_primality` for `modulus512 = 2199023255531`, `modulus768 = 34088624597`, and
  `modulus1024 = 607817174438671`.

All declarations live in `namespace Papers.arxiv_2402_01082` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_01082

open scoped Matrix

/-! ## Single-Bit and Ternary Two-Bit Distinguishers (§2.2, `main.tex:270-278`) -/

/-- Single-bit distinguisher difference: if `a` and `a'` agree outside coordinate `i`, then
`a' ⬝ᵥ s - a ⬝ᵥ s = (a' i - a i) * s i` (Section 2.2, `main.tex:271-273`). -/
theorem singleBitDistinguisher_diff {n q : ℕ} {a a' s : Fin n → ZMod q} {i : Fin n}
    (hagree : ∀ j : Fin n, j ≠ i → a' j = a j) :
    dotProduct a' s - dotProduct a s = (a' i - a i) * s i := by
  rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    rw [hagree j hji, sub_self]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Over a prime modulus `q`, changing coordinate `i` (`a' i ≠ a i`) leaves the noiseless LWE
inner product unchanged if and only if `s i = 0` (Section 2.2, `main.tex:271-273`). -/
theorem singleBitDistinguisher_eq_iff {n q : ℕ} [Fact (Nat.Prime q)]
    {a a' s : Fin n → ZMod q} {i : Fin n}
    (hagree : ∀ j : Fin n, j ≠ i → a' j = a j) (hdiff : a' i ≠ a i) :
    dotProduct a' s = dotProduct a s ↔ s i = 0 := by
  rw [← sub_eq_zero, singleBitDistinguisher_diff hagree, mul_eq_zero]
  simp [sub_eq_zero.not.mpr hdiff]

/-- Two-bit distinguisher difference for standard basis perturbations `a + K • uᵢ` and
`a + K • uⱼ`: their noiseless LWE inner products differ by `K * (s i - s j)`
(Section 2.2, `main.tex:276`). -/
theorem ternaryTwoBitDistinguisher_diff {n q : ℕ} (a s : Fin n → ZMod q) (K : ZMod q)
    (i j : Fin n) :
    dotProduct (a + K • Pi.single i (1 : ZMod q)) s -
      dotProduct (a + K • Pi.single j (1 : ZMod q)) s = K * (s i - s j) := by
  have hsingle : ∀ k : Fin n,
      dotProduct (a + K • Pi.single k (1 : ZMod q)) s = dotProduct a s + K * s k := fun k ↦ by
    rw [add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
  rw [hsingle i, hsingle j]
  ring

/-- Over a prime modulus `q` with nonzero shift `K ≠ 0`, the two-bit distinguisher yields equal
noiseless targets at coordinates `i` and `j` if and only if `s i = s j`
(Section 2.2, `main.tex:276`). -/
theorem ternaryTwoBitDistinguisher_eq_iff {n q : ℕ} [Fact (Nat.Prime q)]
    (a s : Fin n → ZMod q) {K : ZMod q} (hK : K ≠ 0) (i j : Fin n) :
    dotProduct (a + K • Pi.single i (1 : ZMod q)) s =
      dotProduct (a + K • Pi.single j (1 : ZMod q)) s ↔ s i = s j := by
  rw [← sub_eq_zero, ternaryTwoBitDistinguisher_diff, mul_eq_zero]
  simp [hK, sub_eq_zero]

/-- Ternary secret recovery up to global sign: any ternary secret `s₂` sharing the support and
pairwise equality partition of a ternary secret `s₁` equals either `s₁` or `-s₁`, yielding at most
two candidate guesses (Section 2.2, `main.tex:277-278`). -/
theorem ternary_secret_recovered_up_to_sign {n q : ℕ} {s₁ s₂ : Fin n → ZMod q}
    (hs₁ : IsTernarySecret s₁) (hs₂ : IsTernarySecret s₂)
    (hsupp : secretSupport s₁ = secretSupport s₂)
    (hpair : ∀ i ∈ secretSupport s₁, ∀ j ∈ secretSupport s₁, s₁ i = s₁ j ↔ s₂ i = s₂ j) :
    s₂ = s₁ ∨ s₂ = -s₁ := by
  by_cases hempty : (secretSupport s₁).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hempty
    have hi₀_1 : s₁ i₀ = 1 ∨ s₁ i₀ = -1 := by
      rcases (isTernarySecret_iff.mp hs₁) i₀ with h0 | h1 | hn1
      · exact absurd h0 (mem_secretSupport.mp hi₀)
      · exact Or.inl h1
      · exact Or.inr hn1
    have hi₀_2 : s₂ i₀ = 1 ∨ s₂ i₀ = -1 := by
      have hi₀' : i₀ ∈ secretSupport s₂ := hsupp ▸ hi₀
      rcases (isTernarySecret_iff.mp hs₂) i₀ with h0 | h1 | hn1
      · exact absurd h0 (mem_secretSupport.mp hi₀')
      · exact Or.inl h1
      · exact Or.inr hn1
    have hcase : s₂ i₀ = s₁ i₀ ∨ s₂ i₀ = -s₁ i₀ := by
      rcases hi₀_1 with h1 | h1 <;> rcases hi₀_2 with h2 | h2 <;> simp [h1, h2]
    rcases hcase with hsame | hopp
    · left
      funext j
      by_cases hj : j ∈ secretSupport s₁
      · have hj_1 : s₁ j = 1 ∨ s₁ j = -1 := by
          rcases (isTernarySecret_iff.mp hs₁) j with h0 | h1 | hn1
          · exact absurd h0 (mem_secretSupport.mp hj)
          · exact Or.inl h1
          · exact Or.inr hn1
        have hj_2 : s₂ j = 1 ∨ s₂ j = -1 := by
          have hj' : j ∈ secretSupport s₂ := hsupp ▸ hj
          rcases (isTernarySecret_iff.mp hs₂) j with h0 | h1 | hn1
          · exact absurd h0 (mem_secretSupport.mp hj')
          · exact Or.inl h1
          · exact Or.inr hn1
        by_cases heq : s₁ j = s₁ i₀
        · rw [(hpair j hj i₀ hi₀).mp heq, hsame, heq]
        · have hne2 : s₂ j ≠ s₂ i₀ := fun h ↦ heq ((hpair j hj i₀ hi₀).mpr h)
          rw [hsame] at hne2
          rcases hi₀_1 with h1 | h1 <;> rcases hj_1 with h2 | h2 <;> rcases hj_2 with h3 | h3 <;>
            simp_all
      · have hj1 : s₁ j = 0 := by
          by_contra hne
          exact hj (mem_secretSupport.mpr hne)
        have hj2 : s₂ j = 0 := by
          by_contra hne
          exact hj (hsupp.symm ▸ mem_secretSupport.mpr hne)
        rw [hj1, hj2]
    · right
      funext j
      rw [Pi.neg_apply]
      by_cases hj : j ∈ secretSupport s₁
      · have hj_1 : s₁ j = 1 ∨ s₁ j = -1 := by
          rcases (isTernarySecret_iff.mp hs₁) j with h0 | h1 | hn1
          · exact absurd h0 (mem_secretSupport.mp hj)
          · exact Or.inl h1
          · exact Or.inr hn1
        have hj_2 : s₂ j = 1 ∨ s₂ j = -1 := by
          have hj' : j ∈ secretSupport s₂ := hsupp ▸ hj
          rcases (isTernarySecret_iff.mp hs₂) j with h0 | h1 | hn1
          · exact absurd h0 (mem_secretSupport.mp hj')
          · exact Or.inl h1
          · exact Or.inr hn1
        by_cases heq : s₁ j = s₁ i₀
        · rw [(hpair j hj i₀ hi₀).mp heq, hopp, heq]
        · have hne2 : s₂ j ≠ s₂ i₀ := fun h ↦ heq ((hpair j hj i₀ hi₀).mpr h)
          rw [hopp] at hne2
          rcases hi₀_1 with h1 | h1 <;> rcases hj_1 with h2 | h2 <;> rcases hj_2 with h3 | h3 <;>
            simp_all
      · have hj1 : s₁ j = 0 := by
          by_contra hne
          exact hj (mem_secretSupport.mpr hne)
        have hj2 : s₂ j = 0 := by
          by_contra hne
          exact hj (hsupp.symm ▸ mem_secretSupport.mpr hne)
        rw [hj1, hj2, neg_zero]
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    funext j
    have hj1 : s₁ j = 0 := by
      by_contra hne
      have : j ∈ secretSupport s₁ := mem_secretSupport.mpr hne
      rw [hempty] at this
      exact Finset.notMem_empty j this
    have hj2 : s₂ j = 0 := by
      by_contra hne
      have : j ∈ secretSupport s₁ := hsupp ▸ mem_secretSupport.mpr hne
      rw [hempty] at this
      exact Finset.notMem_empty j this
    rw [hj1, hj2]

/-! ## Residual Test and Uniform-Residue Variance (§2.2, `main.tex:280`) -/

/-- When a candidate secret `sStar` equals the true secret `s`, the LWE residual vector equals the
error vector `e` (Section 2.2, `main.tex:280`). -/
theorem residual_of_correct_secret {m n q : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin m → ZMod q) :
    lweSample A s e - A *ᵥ s = e := by
  rw [lweSample_eq_mulVec_add, add_sub_cancel_left]

/-- For a prime modulus `q` and any incorrect candidate secret `sStar ≠ s`, if `a` is uniform on
`(Fin n → ZMod q)`, the residual `(a ⬝ᵥ s + e) - a ⬝ᵥ sStar` is exactly uniformly distributed on
`ZMod q` (Section 2.2, `main.tex:280`). -/
theorem residual_uniform_of_wrong_secret {n q : ℕ} [Fact (Nat.Prime q)]
    {s sStar : Fin n → ZMod q} (hne : sStar ≠ s) (e : ZMod q) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).map
        (fun a ↦ (dotProduct a s + e) - dotProduct a sStar) =
      Cslib.Probability.PMF.uniformOfFintype (ZMod q) := by
  classical
  have hdiff_ne : ∃ i₀ : Fin n, s i₀ - sStar i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    funext i
    exact (sub_eq_zero.mp (hall i)).symm
  obtain ⟨i₀, hi₀⟩ := hdiff_ne
  let d : ZMod q := s i₀ - sStar i₀
  have hd : d ≠ 0 := hi₀
  let f : (Fin n → ZMod q) → ZMod q := fun a ↦ (dotProduct a s + e) - dotProduct a sStar
  have hf_eq : ∀ a : Fin n → ZMod q,
      f a = a i₀ * d + (∑ j ∈ Finset.univ.erase i₀, a j * (s j - sStar j)) + e := fun a ↦ by
    have hdot : dotProduct a s - dotProduct a sStar = ∑ j : Fin n, a j * (s j - sStar j) := by
      rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsplit :
        ∑ j : Fin n, a j * (s j - sStar j) =
          a i₀ * d + ∑ j ∈ Finset.univ.erase i₀, a j * (s j - sStar j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    calc
      f a = (dotProduct a s - dotProduct a sStar) + e := by simp only [f]; ring
      _ = (a i₀ * d + ∑ j ∈ Finset.univ.erase i₀, a j * (s j - sStar j)) + e := by
        rw [hdot, hsplit]
  have hfiber_card : ∀ r : ZMod q,
      (Finset.univ.filter fun a : Fin n → ZMod q ↦ f a = r).card * q =
        Fintype.card (Fin n → ZMod q) := by
    intro r
    let fib := Finset.univ.filter fun a : Fin n → ZMod q ↦ f a = r
    let zeroSlice := Finset.univ.filter fun a : Fin n → ZMod q ↦ a i₀ = 0
    have hfib_eq_slice : fib.card = zeroSlice.card := by
      refine Finset.card_bij
        (fun a _ ↦ Function.update a i₀ 0) ?_ ?_ ?_
      · intro a _
        simp [zeroSlice]
      · intro a₁ ha₁ a₂ ha₂ hupd
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        have hrest : ∀ j : Fin n, j ≠ i₀ → a₁ j = a₂ j := fun j hji ↦ by
          have := congrFun hupd j
          simpa [Function.update, hji] using this
        have hsum_eq :
            ∑ j ∈ Finset.univ.erase i₀, a₁ j * (s j - sStar j) =
              ∑ j ∈ Finset.univ.erase i₀, a₂ j * (s j - sStar j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hrest j (Finset.ne_of_mem_erase hj)]
        have hi0_eq : a₁ i₀ = a₂ i₀ := by
          have h1 := hf_eq a₁
          have h2 := hf_eq a₂
          rw [ha₁] at h1
          rw [ha₂] at h2
          have hmul : a₁ i₀ * d = a₂ i₀ * d := by
            have := h1.symm.trans h2
            rw [hsum_eq] at this
            exact add_right_cancel (add_right_cancel this)
          exact mul_right_cancel₀ hd hmul
        funext j
        by_cases hj : j = i₀
        · subst hj; exact hi0_eq
        · exact hrest j hj
      · intro b hb
        simp only [zeroSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        let val0 : ZMod q :=
          (r - e - ∑ j ∈ Finset.univ.erase i₀, b j * (s j - sStar j)) * d⁻¹
        let a : Fin n → ZMod q := Function.update b i₀ val0
        refine ⟨a, ?_, ?_⟩
        · simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hf_eq a]
          have hsum_a :
              ∑ j ∈ Finset.univ.erase i₀, a j * (s j - sStar j) =
                ∑ j ∈ Finset.univ.erase i₀, b j * (s j - sStar j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [a, Finset.ne_of_mem_erase hj]
          rw [hsum_a]
          have hai0 : a i₀ = val0 := by simp [a]
          rw [hai0]
          simp only [val0, mul_assoc, inv_mul_cancel₀ hd, mul_one]
          ring
        · funext j
          by_cases hj : j = i₀
          · subst hj; simp [a, hb]
          · simp [a, hj]
    have hslice_mul : zeroSlice.card * q = Fintype.card (Fin n → ZMod q) := by
      have hbij :
          (Finset.univ : Finset (Fin n → ZMod q)).card =
            (zeroSlice ×ˢ (Finset.univ : Finset (ZMod q))).card := by
        refine Finset.card_bij (fun a _ ↦ (Function.update a i₀ 0, a i₀)) ?_ ?_ ?_
        · intro a _
          simp [zeroSlice]
        · intro a₁ _ a₂ _ hEq
          have h1 := congrArg Prod.fst hEq
          have h2 := congrArg Prod.snd hEq
          funext j
          by_cases hj : j = i₀
          · subst hj; exact h2
          · have := congrFun h1 j
            simpa [Function.update, hj] using this
        · intro p hp
          simp only [Finset.mem_product, zeroSlice, Finset.mem_filter, Finset.mem_univ,
            true_and] at hp
          refine ⟨Function.update p.1 i₀ p.2, Finset.mem_univ _, ?_⟩
          ext j
          · by_cases hj : j = i₀
            · subst hj; simp [hp]
            · simp [hj]
          · simp
      rw [Finset.card_product, Finset.card_univ, Finset.card_univ, ZMod.card] at hbij
      exact hbij.symm
    rw [hfib_eq_slice, hslice_mul]
  ext r
  rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype]
  have hsum_congr :
      (∑ b : Fin n → ZMod q,
        @ite ENNReal (r = f b) (Classical.propDecidable _)
          (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q) b) 0) =
      ∑ a : Fin n → ZMod q,
        if r = f a then Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q) a else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : r = f a <;> simp [h]
  change (∑ b : Fin n → ZMod q,
    @ite ENNReal (r = f b) (Classical.propDecidable _)
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q) b) 0) =
    (Fintype.card (ZMod q) : ENNReal)⁻¹
  rw [hsum_congr]
  have hsum :
      ∑ a : Fin n → ZMod q,
        (if r = f a then Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q) a else 0) =
      ((Finset.univ.filter fun a : Fin n → ZMod q ↦ f a = r).card : ENNReal) *
        ((Fintype.card (Fin n → ZMod q) : ENNReal)⁻¹) := by
    have hfilter :
        ∑ a : Fin n → ZMod q,
          (if r = f a then Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q) a else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin n → ZMod q ↦ f a = r),
          (Fintype.card (Fin n → ZMod q) : ENNReal)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : f a = r
      · simp [h, Cslib.Probability.PMF.uniformOfFintype_apply]
      · have h' : r ≠ f a := Ne.symm h
        simp [h, h']
    rw [hfilter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ZMod.card]
  have hcard_eq : (Fintype.card (Fin n → ZMod q) : ENNReal) =
      ((Finset.univ.filter fun a : Fin n → ZMod q ↦ f a = r).card : ENNReal) * (q : ENNReal) := by
    exact_mod_cast (hfiber_card r).symm
  have hfib_ne0 :
      ((Finset.univ.filter fun a : Fin n → ZMod q ↦ f a = r).card : ENNReal) ≠ 0 := by
    intro h0
    have htot0 : (Fintype.card (Fin n → ZMod q) : ENNReal) = 0 := by rw [hcard_eq, h0, zero_mul]
    have htot_pos : 0 < Fintype.card (Fin n → ZMod q) := Fintype.card_pos
    exact (Nat.cast_ne_zero.mpr (ne_of_gt htot_pos)) htot0
  have hfib_top :
      ((Finset.univ.filter fun a : Fin n → ZMod q ↦ f a = r).card : ENNReal) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  rw [hcard_eq, ENNReal.mul_inv (Or.inl hfib_ne0) (Or.inl hfib_top), ← mul_assoc,
    ENNReal.mul_inv_cancel hfib_ne0 hfib_top, one_mul]

/-- For an odd modulus `q`, the centered uniform residues `ZMod.valMinAbs` have exact mean `0`. -/
theorem centered_uniform_mean_zero {q : ℕ} [NeZero q] (hq : Odd q) :
    (∑ x : ZMod q, (x.valMinAbs : ℝ)) / (q : ℝ) = 0 := by
  have hsum_zero : ∑ x : ZMod q, (x.valMinAbs : ℝ) = 0 := by
    have hneg :
        ∑ x : ZMod q, (x.valMinAbs : ℝ) = ∑ x : ZMod q, ((-x).valMinAbs : ℝ) :=
      (Equiv.sum_comp (Equiv.neg (ZMod q)) (fun x : ZMod q ↦ (x.valMinAbs : ℝ))).symm
    have hneg2 :
        ∑ x : ZMod q, ((-x).valMinAbs : ℝ) = -(∑ x : ZMod q, (x.valMinAbs : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hne : 2 * x.val ≠ q := by
        obtain ⟨k, rfl⟩ := hq
        omega
      rw [ZMod.valMinAbs_neg_of_ne_half hne]
      push_cast
      rfl
    linarith
  rw [hsum_zero, zero_div]

private lemma sum_sq_range_real (k : ℕ) :
    6 * ∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ 2 =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_Icc_sq_real (k : ℕ) :
    ∑ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (m : ℝ) ^ 2 =
      2 * ∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsub1 : Finset.Icc (-(m + 1 : ℤ)) (m + 1 : ℤ) =
        insert (m + 1 : ℤ) (insert (-(m + 1 : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (m + 1 : ℤ) ∉ insert (-(m + 1 : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : (-(m + 1 : ℤ)) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hcast1 : (-(↑(m + 1) : ℤ)) = -(m + 1 : ℤ) := by push_cast; ring
    have hcast2 : (↑(m + 1) : ℤ) = (m + 1 : ℤ) := by push_cast; ring
    rw [hcast1, hcast2, hsub1, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih,
      Finset.sum_range_succ (fun j : ℕ ↦ (j : ℝ) ^ 2) (m + 1)]
    push_cast
    ring

/-- For an odd modulus `q`, the exact variance of the centered uniform distribution on `ZMod q`
is `(q² - 1) / 12` (so its standard deviation is `√((q² - 1) / 12) < q / √12`, recovering the
asymptotic residual threshold `q / √12` in Section 2.2, `main.tex:280`). -/
theorem centered_uniform_variance {q : ℕ} [NeZero q] (hq : Odd q) :
    (∑ x : ZMod q, (x.valMinAbs : ℝ) ^ 2) / (q : ℝ) = ((q : ℝ) ^ 2 - 1) / 12 ∧
    Real.sqrt ((∑ x : ZMod q, (x.valMinAbs : ℝ) ^ 2) / (q : ℝ)) < (q : ℝ) / Real.sqrt 12 := by
  obtain ⟨k, hk⟩ := hq
  subst hk
  have hsum_eq :
      ∑ x : ZMod (2 * k + 1), (x.valMinAbs : ℝ) ^ 2 =
        ∑ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (m : ℝ) ^ 2 := by
    refine Finset.sum_bij (fun x _ ↦ x.valMinAbs) ?_ ?_ ?_ ?_
    · intro x _
      rw [Finset.mem_Icc]
      have hmem := ZMod.valMinAbs_mem_Ioc x
      simp only [Set.mem_Ioc] at hmem
      omega
    · intro x₁ _ x₂ _ hEq
      exact ZMod.valMinAbs_inj.mp hEq
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨(m : ZMod (2 * k + 1)), Finset.mem_univ _, ?_⟩
      exact (ZMod.valMinAbs_spec (m : ZMod (2 * k + 1)) m).mpr ⟨rfl, by simp; omega⟩
    · intro _ _; rfl
  have hqpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hvar :
      (∑ x : ZMod (2 * k + 1), (x.valMinAbs : ℝ) ^ 2) / ((2 * k + 1 : ℕ) : ℝ) =
        (((2 * k + 1 : ℕ) : ℝ) ^ 2 - 1) / 12 := by
    rw [hsum_eq, sum_Icc_sq_real k]
    have h6 := sum_sq_range_real k
    have hsum_val :
        ∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ 2 =
          (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
      linarith
    rw [hsum_val]
    have hqne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hqpos
    push_cast
    field_simp [hqne]
    ring
  refine ⟨hvar, ?_⟩
  rw [hvar]
  have hlt : (((2 * k + 1 : ℕ) : ℝ) ^ 2 - 1) / 12 < (((2 * k + 1 : ℕ) : ℝ) ^ 2) / 12 := by
    linarith
  calc
    Real.sqrt ((((2 * k + 1 : ℕ) : ℝ) ^ 2 - 1) / 12)
      < Real.sqrt ((((2 * k + 1 : ℕ) : ℝ) ^ 2) / 12) := by
          refine Real.sqrt_lt_sqrt ?_ hlt
          have h1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
          nlinarith
    _ = ((2 * k + 1 : ℕ) : ℝ) / Real.sqrt 12 := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (le_of_lt hqpos)]

/-! ## `NoMod` Zero-Wrap-Around Characterization (§2.2, App. F, `main.tex:283, 1116`) -/

/-- Exact wrap-around characterization of `NoMod` (Appendix F, `main.tex:1116`): for any LWE pair
`b ≡ a ⬝ᵥ s + e (mod q)` with centered integer error `2 * |e| < q`, there exists a unique wrap
count `k : ℤ` with `(∑ i, (a i).valMinAbs * s i) + e = b.valMinAbs + k * q`, and `IsNoModPair`
holds if and only if `k = 0` (equivalently, no modular wrap-around occurs). -/
theorem noMod_iff_zero_wraparound {n q : ℕ} [NeZero q]
    (a : Fin n → ZMod q) (s : Fin n → ℤ) (e : ℤ) (b : ZMod q)
    (hlwe : b = dotProduct a (fun i ↦ (s i : ZMod q)) + (e : ZMod q))
    (he : 2 * |e| < (q : ℤ)) :
    (∃! k : ℤ, (∑ i : Fin n, (a i).valMinAbs * s i) + e = b.valMinAbs + k * (q : ℤ)) ∧
    (IsNoModPair q a b s ↔ (∑ i : Fin n, (a i).valMinAbs * s i) + e = b.valMinAbs) := by
  have hqpos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hcongr :
      (((∑ i : Fin n, (a i).valMinAbs * s i) + e - b.valMinAbs : ℤ) : ZMod q) = 0 := by
    push_cast
    rw [hlwe, dotProduct]
    ring
  have hdvd : (q : ℤ) ∣ (∑ i : Fin n, (a i).valMinAbs * s i) + e - b.valMinAbs :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcongr
  obtain ⟨k, hk⟩ := hdvd
  have hk_eq : (∑ i : Fin n, (a i).valMinAbs * s i) + e = b.valMinAbs + k * (q : ℤ) := by
    linarith
  have hres : noModResidual a b s = k * (q : ℤ) - e := by
    rw [noModResidual_eq]
    linarith
  constructor
  · refine ⟨k, hk_eq, fun k' hk' ↦ ?_⟩
    have hmul : k' * (q : ℤ) = k * (q : ℤ) := by linarith
    exact mul_right_cancel₀ (ne_of_gt hqpos) hmul
  · rw [isNoModPair_iff, hres]
    constructor
    · intro hlt
      have hk0 : k = 0 := by
        by_contra hkne
        have habs_k : 1 ≤ |k| := Int.one_le_abs hkne
        have h1 : (q : ℤ) ≤ |k * (q : ℤ)| := by
          rw [abs_mul, abs_of_pos hqpos]
          nlinarith
        have htri : |k * (q : ℤ)| - |e| ≤ |k * (q : ℤ) - e| := abs_sub_abs_le_abs_sub _ _
        linarith
      rw [hk_eq, hk0, zero_mul, add_zero]
    · intro hnowrap
      have hmul0 : k * (q : ℤ) = 0 := by linarith
      have hk0 : k = 0 := (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hqpos)
      rw [hk0, zero_mul, zero_sub, abs_neg]
      exact he

/-- Witness illustrating the boundary difference between Section 2.2 (`main.tex:283`, describing
`NoMod` via `a ⬝ᵥ s ∈ (-q/2, q/2)`) and Appendix F (`main.tex:1116`, computing
`|a ⬝ᵥ s - b| < q/2`): for `q = 5`, `a = ![2]`, `s = ![1]`, `e = 1`, we have `2 * |a ⬝ᵥ s| = 4 < 5`
yet `b = 3 ≡ -2 (mod 5)` wraps around, so `IsNoModPair 5 a b s` is false. -/
theorem noMod_boundary_with_error_witness :
    let a : Fin 1 → ZMod 5 := ![2]
    let s : Fin 1 → ℤ := ![1]
    let b : ZMod 5 := dotProduct a (fun i ↦ (s i : ZMod 5)) + (1 : ZMod 5)
    2 * |∑ i : Fin 1, (a i).valMinAbs * s i| < (5 : ℤ) ∧ ¬IsNoModPair 5 a b s := by
  intro a s b
  have ha0 : (a 0).valMinAbs = 2 := by decide
  have hb0 : b.valMinAbs = -2 := by decide
  rw [isNoModPair_iff, noModResidual_eq]
  simp only [Fin.sum_univ_one, ha0, hb0, s, Matrix.cons_val_zero]
  norm_num

/-! ## Certified Primality of Appendix B Moduli (`main.tex:743`) -/

private def modPow16 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, e, p =>
      if e = 0 then 1 % p
      else
        let h := modPow16 fuel a (e / 16) p
        let h2 := (h * h) % p
        let h4 := (h2 * h2) % p
        let h8 := (h4 * h4) % p
        let h16 := (h8 * h8) % p
        let r := (a ^ (e % 16)) % p
        (h16 * r) % p

private lemma modPow16_lt {fuel a e p : ℕ} (hp : 0 < p) :
    modPow16 (fuel + 1) a e p < p := by
  unfold modPow16
  split_ifs
  · exact Nat.mod_lt _ hp
  · exact Nat.mod_lt _ hp

private lemma modPow16_cast (fuel a e p : ℕ) (he : e < 16 ^ fuel) :
    ((modPow16 fuel a e p : ℕ) : ZMod p) = (a : ZMod p) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [modPow16]
  | succ f ih =>
    unfold modPow16
    by_cases he0 : e = 0
    · subst he0
      simp
    · simp only [he0, ↓reduceIte]
      have hdiv_lt : e / 16 < 16 ^ f := by
        rw [pow_succ] at he
        omega
      have hhalf := ih (e / 16) hdiv_lt
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, hhalf]
      have hpow16 :
          ((((a : ZMod p) ^ (e / 16) * (a : ZMod p) ^ (e / 16)) *
            ((a : ZMod p) ^ (e / 16) * (a : ZMod p) ^ (e / 16))) *
           (((a : ZMod p) ^ (e / 16) * (a : ZMod p) ^ (e / 16)) *
            ((a : ZMod p) ^ (e / 16) * (a : ZMod p) ^ (e / 16)))) *
          ((((a : ZMod p) ^ (e / 16) * (a : ZMod p) ^ (e / 16)) *
            ((a : ZMod p) ^ (e / 16) * (a : ZMod p) ^ (e / 16))) *
           (((a : ZMod p) ^ (e / 16) * (a : ZMod p) ^ (e / 16)) *
            ((a : ZMod p) ^ (e / 16) * (a : ZMod p) ^ (e / 16)))) =
            (a : ZMod p) ^ (16 * (e / 16)) := by
        simp only [← pow_add]
        congr 1
        omega
      rw [hpow16, ← pow_add, Nat.div_add_mod]

private lemma prime_dvd_factor_list {r : ℕ} (hr : r.Prime) :
    ∀ (exps : List (ℕ × ℕ)), (∀ x ∈ exps, x.1.Prime) →
      r ∣ (exps.map fun x ↦ x.1 ^ x.2).prod → ∃ x ∈ exps, r = x.1
  | [], _, hdvd => by
    simp only [List.map_nil, List.prod_nil] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hr.ne_one
  | x :: xs, hprime, hdvd => by
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hr.dvd_mul.mp hdvd with hhead | htail
    · have hx : x.1.Prime := hprime x List.mem_cons_self
      have hr_dvd : r ∣ x.1 := hr.dvd_of_dvd_pow hhead
      exact ⟨x, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hr hx).mp hr_dvd⟩
    · obtain ⟨y, hy_mem, hy_eq⟩ :=
        prime_dvd_factor_list hr xs (fun z hz ↦ hprime z (List.mem_cons_of_mem _ hz)) htail
      exact ⟨y, List.mem_cons_of_mem _ hy_mem, hy_eq⟩

private lemma prime_of_lucas_cert {p a : ℕ} (hp : 1 < p) (he : p - 1 < 16 ^ 13)
    (h1 : modPow16 13 a (p - 1) p = 1)
    (exps : List (ℕ × ℕ))
    (hfac : p - 1 = (exps.map fun x ↦ x.1 ^ x.2).prod)
    (hprime : ∀ x ∈ exps, x.1.Prime)
    (hne : (exps.all fun x ↦ modPow16 13 a ((p - 1) / x.1) p != 1) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← modPow16_cast 13 a (p - 1) p he, h1, Nat.cast_one]
  · intro r hr hdvd
    rw [hfac] at hdvd
    obtain ⟨x, hx_mem, rfl⟩ := prime_dvd_factor_list hr exps hprime hdvd
    have hall := List.all_eq_true.mp hne x hx_mem
    have hneq : modPow16 13 a ((p - 1) / x.1) p ≠ 1 := by
      simpa [bne_iff_ne] using hall
    have hdiv_lt : (p - 1) / x.1 < 16 ^ 13 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) he
    have hlt_p : modPow16 13 a ((p - 1) / x.1) p < p :=
      modPow16_lt (fuel := 12) (by omega)
    rw [← modPow16_cast 13 a ((p - 1) / x.1) p hdiv_lt]
    intro hEq
    have hv := congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hlt_p,
      Nat.mod_eq_of_lt hp] at hv
    exact hneq hv

private lemma prime_2969 : Nat.Prime 2969 := by
  refine prime_of_lucas_cert (a := 3) (by norm_num) (by norm_num) rfl
    [(2, 3), (7, 1), (53, 1)] rfl ?_ rfl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

private lemma prime_5939 : Nat.Prime 5939 := by
  refine prime_of_lucas_cert (a := 2) (by norm_num) (by norm_num) rfl
    [(2, 1), (2969, 1)] rfl ?_ rfl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · norm_num
  · exact prime_2969

private lemma prime_861089 : Nat.Prime 861089 := by
  refine prime_of_lucas_cert (a := 3) (by norm_num) (by norm_num) rfl
    [(2, 5), (71, 1), (379, 1)] rfl ?_ rfl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

private lemma prime_696653 : Nat.Prime 696653 := by
  refine prime_of_lucas_cert (a := 2) (by norm_num) (by norm_num) rfl
    [(2, 2), (11, 1), (71, 1), (223, 1)] rfl ?_ rfl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_1033 : Nat.Prime 1033 := by
  refine prime_of_lucas_cert (a := 5) (by norm_num) (by norm_num) rfl
    [(2, 3), (3, 1), (43, 1)] rfl ?_ rfl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

private lemma prime_4133 : Nat.Prime 4133 := by
  refine prime_of_lucas_cert (a := 2) (by norm_num) (by norm_num) rfl
    [(2, 2), (1033, 1)] rfl ?_ rfl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · norm_num
  · exact prime_1033

private lemma prime_24799 : Nat.Prime 24799 := by
  refine prime_of_lucas_cert (a := 6) (by norm_num) (by norm_num) rfl
    [(2, 1), (3, 1), (4133, 1)] rfl ?_ rfl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_4133

private lemma prime_1042081 : Nat.Prime 1042081 := by
  refine prime_of_lucas_cert (a := 14) (by norm_num) (by norm_num) rfl
    [(2, 5), (3, 1), (5, 1), (13, 1), (167, 1)] rfl ?_ rfl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_116713073 : Nat.Prime 116713073 := by
  refine prime_of_lucas_cert (a := 6) (by norm_num) (by norm_num) rfl
    [(2, 4), (7, 1), (1042081, 1)] rfl ?_ rfl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1042081

/-- Certified primality of `modulus512 = 2199023255531` (`n = 512`, `log₂ q ≈ 41`) from Appendix B
(`main.tex:743`). -/
theorem prime_modulus512 : Nat.Prime modulus512 := by
  change Nat.Prime 2199023255531
  refine prime_of_lucas_cert (a := 2) (by norm_num) (by norm_num) rfl
    [(2, 1), (5, 1), (43, 1), (5939, 1), (861089, 1)] rfl ?_ rfl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5939
  · exact prime_861089

/-- Certified primality of `modulus768 = 34088624597` (`n = 768`, `log₂ q ≈ 35`) from Appendix B
(`main.tex:743`). -/
theorem prime_modulus768 : Nat.Prime modulus768 := by
  change Nat.Prime 34088624597
  refine prime_of_lucas_cert (a := 2) (by norm_num) (by norm_num) rfl
    [(2, 2), (13, 1), (941, 1), (696653, 1)] rfl ?_ rfl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_696653

/-- Certified primality of `modulus1024 = 607817174438671` (`n = 1024`, `log₂ q ≈ 50`) from
Appendix B (`main.tex:743`). -/
theorem prime_modulus1024 : Nat.Prime modulus1024 := by
  change Nat.Prime 607817174438671
  refine prime_of_lucas_cert (a := 3) (by norm_num) (by norm_num) rfl
    [(2, 1), (3, 1), (5, 1), (7, 1), (24799, 1), (116713073, 1)] rfl ?_ rfl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_24799
  · exact prime_116713073

/-- Unconditional non-degenerate witness jointly inhabiting `IsTernarySecret`, pairwise sign
equivalence on a weight-`2` support in dimension `n = 4` over `ZMod 5`, and `IsNoModPair` with
nonzero centered error `e = -1` (`2 * |e| < 5`) and nonzero inner product. -/
theorem recovery_and_noMod_nondegenerate_witness :
    ∃ (a : Fin 4 → ZMod 5) (sInt : Fin 4 → ℤ) (e : ℤ) (b : ZMod 5),
      let s : Fin 4 → ZMod 5 := fun i ↦ (sInt i : ZMod 5)
      IsTernarySecret s ∧ hammingNorm s = 2 ∧
      b = dotProduct a s + (e : ZMod 5) ∧
      e ≠ 0 ∧ 2 * |e| < (5 : ℤ) ∧
      IsNoModPair 5 a b sInt := by
  let a : Fin 4 → ZMod 5 := ![1, 2, 0, -1]
  let sInt : Fin 4 → ℤ := ![1, 0, 0, -1]
  let s : Fin 4 → ZMod 5 := fun i ↦ (sInt i : ZMod 5)
  let e : ℤ := -1
  let b : ZMod 5 := dotProduct a s + (e : ZMod 5)
  refine ⟨a, sInt, e, b, ?_, ?_, rfl, by norm_num, by norm_num, ?_⟩
  · exact isTernarySecret_iff.mpr fun i ↦ by fin_cases i <;> simp [sInt]
  · decide
  · rw [isNoModPair_iff, noModResidual_eq]
    have ha0 : (a 0).valMinAbs = 1 := by decide
    have ha1 : (a 1).valMinAbs = 2 := by decide
    have ha2 : (a 2).valMinAbs = 0 := by decide
    have ha3 : (a 3).valMinAbs = -1 := by decide
    have hb : b.valMinAbs = 1 := by decide
    simp only [Fin.sum_univ_four, ha0, ha1, ha2, ha3, hb, sInt, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num

end Papers.arxiv_2402_01082
