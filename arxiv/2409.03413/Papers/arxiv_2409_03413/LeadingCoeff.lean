module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Markó, "New bound on small range sum
   polynomials of degree (p-1)/2", arXiv:2409.03413, https://arxiv.org/abs/2409.03413.
   Original paper copyright (c) 2024 Ádám Markó, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2409_03413.CharacterBounds
public import Papers.arxiv_2409_03413.DegreeBound

/-!
# Leading Coefficient Classification for Minimal-Degree Small Range Sum Polynomials

Formalization of Subsection 3.1 of Ádám Markó,
*New bound on small range sum polynomials of degree $\frac{p-1}{2}$* (`arXiv:2409.03413`,
`main.tex`, lines 331–500), proved completely in Lean with standard
axioms:

1. **Quadratic nonresidue scaling**: precomposing a polynomial $f \in \mathbb{F}_p[x]$ of degree
   $\frac{p-1}{2}$ and range sum $p$ with $x \mapsto a x$ for a quadratic nonresidue $a$ preserves
   the degree and range sum while negating the leading coefficient
   (`ZMod.comp_C_mul_X_of_legendreSym_eq_neg_one`), reducing the classification to leading
   coefficients $c \in \{1, \dots, \frac{p-1}{2}\}$.
2. **High-multiplicity excess element**: for primes $p \ge 23$, when $f$ has degree $\frac{p-1}{2}$,
   range sum $p$, and leading coefficient $\frac{p-1}{2}$, there exists $\beta' \in \mathbb{F}_p$
   whose multiplicity in `ZMod.excessMultiset f` is at least $\frac{p-3}{2}$ and whose shifted
   Legendre difference equals `f.leadingCoeff.val`
   (`ZMod.exists_excess_high_mult_of_leadingCoeff_eq_half_sub_one`).
3. **Leading-coefficient four-value theorem**: for primes $p \ge 23$, any polynomial
   $f \in \mathbb{F}_p[x]$ of degree $\frac{p-1}{2}$ with `ZMod.polyRangeSum f = p` satisfies
   $f.\mathrm{leadingCoeff} \in \{1, \frac{p-1}{2}, \frac{p+1}{2}, -1\}$
   (`ZMod.leadingCoeff_mem_of_natDegree_eq_half_sub_one`).

## Main declarations

- `ZMod.comp_C_mul_X_of_legendreSym_eq_neg_one`: quadratic nonresidue scaling for polynomials of
  degree `(p - 1) / 2` and range sum `p`.
- `ZMod.exists_excess_high_mult_of_leadingCoeff_eq_half_sub_one`: existence of an excess element of
  multiplicity at least `(p - 3) / 2` in the `c` branch when `f.leadingCoeff = (p - 1) / 2`.
- `ZMod.leadingCoeff_mem_of_natDegree_eq_half_sub_one`: complete four-value classification of
  `f.leadingCoeff` for primes `23 ≤ p`.

## Source correspondence

- `main.tex` (Subsection 3.1, line 339):
  `ZMod.comp_C_mul_X_of_legendreSym_eq_neg_one`.
- `main.tex` (Subsection 3.1, lines 334–500):
  `ZMod.exists_excess_high_mult_of_leadingCoeff_eq_half_sub_one`,
  `ZMod.leadingCoeff_mem_of_natDegree_eq_half_sub_one`.

## Formalization Notes

- **Line 352 (`main.tex:352–356`)**: the text states that at most one $\gamma$ satisfies
  $\sum_{\alpha \in A} (\frac{\alpha - \gamma}{p}) \le -\frac{p-1}{4}$ and writes
  $-\frac{p-1}{4} - \frac{p-1}{2} = -\frac{3p+1}{4}$. When $p \equiv 1 \pmod{4}$, equality
  $-\frac{p-1}{4}$ can hold at two distinct shifts, whereas strict inequality $< -\frac{p-1}{4}$
  occurs at most once (`ZMod.eq_of_four_mul_sum_legendreSym_lt_neg`); at the other shift in
  $\Gamma^+$, $S_A(\gamma) - S_B(\gamma) \ge -\frac{p-1}{4} - \frac{p-1}{2} = -\frac{3p-3}{4} >
  -\frac{3p+1}{4} \ge c - p$.
- **Line 371 (`main.tex:371`)**: the upper endpoint in "$\frac{p-1}{3} \ge c > \frac{p}{4}$" is a
  leftover for $\frac{p-1}{2} \ge c > \frac{p}{4}$ (per line 339); the quadratic identity
  $16 c (p - c) - 3 p^2 = (4c - p)(3p - 4c) > 0$ holds throughout $\frac{p}{4} < c \le
  \frac{p-1}{2}$.
- **Line 408 (`main.tex:408`)**: the upper bound $\sum_{\gamma \in \Gamma^+}
  (\frac{\beta'' - \gamma}{p}) \le \frac{p-1}{4} - t + 1$ applies to $\beta'' \neq \beta'$ (for
  $\beta'' = \beta'$ the sum is $\frac{p-1}{4} + t$), and holds sharply without the $+ 1$ term by
  `ZMod.two_mul_abs_sum_gamma_legendreSym_add_le`.
- **Line 429 (`main.tex:429`)**: the displayed lower bound has $+\frac{\sqrt{p(p^2-1)}}{4}$ instead
  of $-\frac{\sqrt{p(p^2-1)}}{4}$ (cf. line 380).
- **Line 485 (`main.tex:485`)**: two distinct shifts can satisfy $|\sum_{\alpha \in A}
  (\frac{\alpha - \gamma}{p})| > \frac{p-1}{4}$ if their sums have opposite signs; uniqueness holds
  with fixed positive sign $\sum_{\alpha \in A} (\frac{\alpha - \gamma}{p}) > \frac{p-1}{4}$
  (`ZMod.eq_of_four_mul_sum_legendreSym_gt`), which suffices because both $\gamma \in \Gamma_+$ and
  $\beta'$ have positive sum exceeding $\frac{p-1}{4}$.
- **Lines 490–499 (`main.tex:490–499`)**: writing $|\Gamma_+| = \frac{p-1}{2} - c$ implicitly
  assumes $\beta' \notin \Gamma^+$ ($r_{\beta'} = c$). In the complementary case $\beta' \in
  \Gamma^+$ ($r_{\beta'} = c - p$), partitioning $\{\gamma : (\frac{\beta' - \gamma}{p}) = 1\}$ into
  $\Gamma^+ \setminus \{\beta'\}$ and $\Gamma_+$ yields $|\Gamma_+| = \frac{p+1}{2} - c$, which
  together with $c \le \frac{p-1}{2}$ and $|\Gamma_+| \le 1$ forces $c = \frac{p-1}{2}$ and
  $|\Gamma_+| = 1$; any $\gamma_0 \in \Gamma_+$ then satisfies $S_A(\gamma_0) = S_B(\gamma_0) +
  \frac{p-1}{2} \ge 1 + \frac{p-1}{2} > |A|$, ruling out $\beta' \in \Gamma^+$.
-/

@[expose] public section

open Polynomial Finset

namespace Papers.arxiv_2409_03413

section NonresidueScaling

variable {p : ℕ} [Fact p.Prime]

private lemma exists_legendreSym_val_eq_neg_one (hp : p ≠ 2) :
    ∃ a : ZMod p, legendreSym p (a.val : ℤ) = -1 := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have hcard := card_filter_legendreSym_sub_eq_neg_one hp (0 : ZMod p)
  have hpos : 0 < (Finset.univ.filter fun γ : ZMod p ↦
      legendreSym p ((0 - γ : ZMod p).val : ℤ) = -1).card := by
    omega
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hpos
  exact ⟨-γ, by simpa only [zero_sub] using (Finset.mem_filter.mp hγ).2⟩

private lemma ne_zero_of_legendreSym_val_eq_neg_one {a : ZMod p}
    (hleg : legendreSym p (a.val : ℤ) = -1) : a ≠ 0 := by
  rintro rfl
  simp at hleg

private lemma pow_half_sub_one_of_legendreSym_eq_neg_one (hp : p ≠ 2) {a : ZMod p}
    (hleg : legendreSym p (a.val : ℤ) = -1) :
    a ^ ((p - 1) / 2) = -1 := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp_div : p / 2 = (p - 1) / 2 := by omega
  have hpow : (legendreSym p (a.val : ℤ) : ZMod p) = (((a.val : ℤ) : ZMod p)) ^ (p / 2) :=
    legendreSym.eq_pow p (a.val : ℤ)
  rw [hleg, Int.cast_neg, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val, hp_div] at hpow
  exact hpow.symm

/-- Scaling `f : Polynomial (ZMod p)` by a quadratic nonresidue `a`
(`legendreSym p (a.val : ℤ) = -1`) in odd prime characteristic `p ≠ 2` preserves degree
`(p - 1) / 2` and range sum `p`, while negating `f.leadingCoeff`. -/
theorem comp_C_mul_X_of_legendreSym_eq_neg_one (hp : p ≠ 2) {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p) {a : ZMod p}
    (hleg : legendreSym p (a.val : ℤ) = -1) :
    (f.comp (C a * X)).natDegree = (p - 1) / 2 ∧
      polyRangeSum (f.comp (C a * X)) = p ∧
      (f.comp (C a * X)).leadingCoeff = -f.leadingCoeff := by
  have ha : a ≠ 0 := ne_zero_of_legendreSym_val_eq_neg_one hleg
  have hq_deg : (C a * X).natDegree = 1 := natDegree_C_mul_X a ha
  have hq_lc : (C a * X).leadingCoeff = a := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [natDegree_comp, hdeg, hq_deg, mul_one]
  · have hcomp : f.comp (C a * X) = f.comp (C a * X + C 0) := by simp
    rw [hcomp, polyRangeSum_comp_affine f ha 0, hsum]
  · rw [leadingCoeff_comp (by omega : (C a * X).natDegree ≠ 0), hq_lc, hdeg,
      pow_half_sub_one_of_legendreSym_eq_neg_one hp hleg, mul_neg_one]

end NonresidueScaling

section MultisetAndSumHelpers

private lemma abs_legendreSym_le_one {p : ℕ} [Fact p.Prime] (a : ℤ) :
    -1 ≤ legendreSym p a ∧ legendreSym p a ≤ 1 := by
  by_cases ha : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p a).mpr ha]
    norm_num
  · rcases legendreSym.eq_one_or_neg_one p ha with h1 | h1 <;> rw [h1] <;> norm_num

private lemma multiset_sum_le_of_forall_le {α : Type*} (M : Multiset α) (g : α → ℤ) {K : ℤ}
    (hK : ∀ x ∈ M, g x ≤ K) : (M.map g).sum ≤ (M.card : ℤ) * K := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a N ih =>
    have ha : g a ≤ K := hK a (Multiset.mem_cons_self a N)
    have hN : (N.map g).sum ≤ (N.card : ℤ) * K :=
      ih fun x hx ↦ hK x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    linarith

private lemma multiset_sum_ge_of_forall_ge {α : Type*} (M : Multiset α) (g : α → ℤ) {K : ℤ}
    (hK : ∀ x ∈ M, K ≤ g x) : (M.card : ℤ) * K ≤ (M.map g).sum := by
  have hneg := multiset_sum_le_of_forall_le M (fun x ↦ -g x) (K := -K)
    fun x hx ↦ neg_le_neg (hK x hx)
  have hsum : (M.map fun x ↦ -g x).sum = -(M.map g).sum := by
    clear hK hneg
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a N ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih, neg_add]
  linarith

private lemma abs_multiset_sum_le_of_forall_abs_le {α : Type*} (M : Multiset α) (g : α → ℤ)
    {K : ℤ} (hK : ∀ x ∈ M, |g x| ≤ K) : |(M.map g).sum| ≤ (M.card : ℤ) * K := by
  rw [abs_le]
  refine ⟨?_, multiset_sum_le_of_forall_le M g fun x hx ↦ (abs_le.mp (hK x hx)).2⟩
  have hge := multiset_sum_ge_of_forall_ge M g (K := -K) fun x hx ↦ (abs_le.mp (hK x hx)).1
  linarith

private lemma sum_finset_multiset_map_comm {α β : Type*} (S : Finset α) (M : Multiset β)
    (F : α → β → ℤ) :
    ∑ a ∈ S, (M.map fun b ↦ F a b).sum = (M.map fun b ↦ ∑ a ∈ S, F a b).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons b N ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]

private lemma multiset_eq_replicate_add_filter_ne {p : ℕ} (M : Multiset (ZMod p)) (b : ZMod p) :
    M = Multiset.replicate (M.count b) b + M.filter (· ≠ b) := by
  ext x
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  by_cases h : b = x
  · subst h
    simp
  · have h' : x ≠ b := Ne.symm h
    simp [h, h']

private lemma card_eq_count_add_card_filter_ne {p : ℕ} (M : Multiset (ZMod p)) (b : ZMod p) :
    M.card = M.count b + (M.filter (· ≠ b)).card := by
  conv_lhs => rw [multiset_eq_replicate_add_filter_ne M b]
  simp

private lemma map_sum_eq_count_mul_add_filter_ne {p : ℕ} (M : Multiset (ZMod p)) (b : ZMod p)
    (g : ZMod p → ℤ) :
    (M.map g).sum = (M.count b : ℤ) * g b + ((M.filter (· ≠ b)).map g).sum := by
  conv_lhs => rw [multiset_eq_replicate_add_filter_ne M b]
  simp

end MultisetAndSumHelpers

section LeadingCoeffClassification

variable {p : ℕ} [Fact p.Prime]

private def rootFinset (f : Polynomial (ZMod p)) : Finset (ZMod p) :=
  Finset.univ.filter fun x : ZMod p ↦ f.eval x = 0

private def rootLegSum (f : Polynomial (ZMod p)) (γ : ZMod p) : ℤ :=
  ∑ α ∈ rootFinset f, legendreSym p ((α - γ : ZMod p).val : ℤ)

private def excessLegSum (f : Polynomial (ZMod p)) (γ : ZMod p) : ℤ :=
  ((excessMultiset f).map fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)).sum

private def gammaSubFinset (f : Polynomial (ZMod p)) : Finset (ZMod p) :=
  Finset.univ.filter fun γ : ZMod p ↦
    rootLegSum f γ - excessLegSum f γ = (f.leadingCoeff.val : ℤ) - p

private def shiftGammaSum (Γ : Finset (ZMod p)) (β : ZMod p) : ℤ :=
  ∑ γ ∈ Γ, legendreSym p ((β - γ : ZMod p).val : ℤ)

private lemma card_rootFinset_and_excessMultiset {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p) :
    (rootFinset f).card = (p - 1) / 2 ∧ (excessMultiset f).card = (p - 1) / 2 := by
  have hA : (rootFinset f).card = (p - 1) / 2 :=
    (splits_of_natDegree_eq_half_sub_one hdeg hsum).2.2
  have hB : (excessMultiset f).card = (p - 1) / 2 := by
    rw [card_excessMultiset_eq_card_roots hsum]
    exact hA
  exact ⟨hA, hB⟩

private lemma rootLegSum_bounds {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p) (γ : ZMod p) :
    -(((p - 1) / 2 : ℕ) : ℤ) ≤ rootLegSum f γ ∧
      rootLegSum f γ ≤ (((p - 1) / 2 : ℕ) : ℤ) := by
  have hA := (card_rootFinset_and_excessMultiset hdeg hsum).1
  have hlo := Finset.card_nsmul_le_sum (rootFinset f)
    (fun α ↦ legendreSym p ((α - γ : ZMod p).val : ℤ)) (-1 : ℤ)
    fun α _ ↦ (abs_legendreSym_le_one (p := p) _).1
  have hhi := Finset.sum_le_card_nsmul (rootFinset f)
    (fun α ↦ legendreSym p ((α - γ : ZMod p).val : ℤ)) (1 : ℤ)
    fun α _ ↦ (abs_legendreSym_le_one (p := p) _).2
  rw [hA, nsmul_eq_mul, mul_neg_one] at hlo
  rw [hA, nsmul_eq_mul, mul_one] at hhi
  exact ⟨hlo, hhi⟩

private lemma excessLegSum_bounds {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p) (γ : ZMod p) :
    -(((p - 1) / 2 : ℕ) : ℤ) ≤ excessLegSum f γ ∧
      excessLegSum f γ ≤ (((p - 1) / 2 : ℕ) : ℤ) := by
  have hB := (card_rootFinset_and_excessMultiset hdeg hsum).2
  have hlo := multiset_sum_ge_of_forall_ge (excessMultiset f)
    (fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)) (K := -1)
    fun _ _ ↦ (abs_legendreSym_le_one (p := p) _).1
  have hhi := multiset_sum_le_of_forall_le (excessMultiset f)
    (fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)) (K := 1)
    fun _ _ ↦ (abs_legendreSym_le_one (p := p) _).2
  rw [hB, mul_neg_one] at hlo
  rw [hB, mul_one] at hhi
  exact ⟨hlo, hhi⟩

/-- Rules out `2 ≤ f.leadingCoeff.val` with `4 * f.leadingCoeff.val ≤ p` (`main.tex:352–357`). -/
private lemma not_two_le_and_four_mul_le (hp : p ≠ 2) {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p)
    (hc2 : 2 ≤ f.leadingCoeff.val) (hc4 : 4 * f.leadingCoeff.val ≤ p) : False := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hc4' : 4 * f.leadingCoeff.val ≤ p - 1 := by omega
  have hcard : (gammaSubFinset f).card = f.leadingCoeff.val :=
    card_gamma_eq_leadingCoeff_val hp hdeg hsum
  have hgt1 : 1 < (gammaSubFinset f).card := by omega
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := Finset.one_lt_card.mp hgt1
  have hex : ∃ γ ∈ gammaSubFinset f, -((p : ℤ) - 1) ≤ 4 * rootLegSum f γ := by
    by_contra! hall
    exact hne (eq_of_four_mul_sum_legendreSym_lt_neg hp (rootFinset f)
      (hall γ₁ hγ₁) (hall γ₂ hγ₂))
  obtain ⟨γ, hγ, hSA⟩ := hex
  have hbranch : rootLegSum f γ - excessLegSum f γ = (f.leadingCoeff.val : ℤ) - p :=
    (Finset.mem_filter.mp hγ).2
  have hSB : excessLegSum f γ ≤ (((p - 1) / 2 : ℕ) : ℤ) :=
    (excessLegSum_bounds hdeg hsum γ).2
  have hhalf : 2 * (((p - 1) / 2 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  omega

/-- Establishes `(p : ℤ) ^ 2 < 8 * ∑_{β ∈ B} S_{Γ⁺}(β)` when `23 ≤ p` and
`p / 4 < c ≤ (p - 1) / 2` (`main.tex:367–385`). -/
private lemma sq_lt_eight_mul_sum_gammaSubFinset (hp : 23 ≤ p) {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p)
    (hc_lo : p < 4 * f.leadingCoeff.val) (hc_hi : f.leadingCoeff.val ≤ (p - 1) / 2) :
    (p : ℤ) ^ 2 < 8 * ((excessMultiset f).map (shiftGammaSum (gammaSubFinset f))).sum := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  let c : ℕ := f.leadingCoeff.val
  let Γ : Finset (ZMod p) := gammaSubFinset f
  have hΓ_card : Γ.card = c := card_gamma_eq_leadingCoeff_val hp2 hdeg hsum
  have hswap : ((excessMultiset f).map (shiftGammaSum Γ)).sum = ∑ γ ∈ Γ, excessLegSum f γ :=
    (sum_finset_multiset_map_comm Γ (excessMultiset f)
      fun γ β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)).symm
  have hsum_eq : ∑ γ ∈ Γ, excessLegSum f γ =
      (c : ℤ) * ((p : ℤ) - c) + ∑ γ ∈ Γ, rootLegSum f γ := by
    have hpt : ∀ γ ∈ Γ, excessLegSum f γ = ((p : ℤ) - c) + rootLegSum f γ := fun γ hγ ↦ by
      have hbr : rootLegSum f γ - excessLegSum f γ = (c : ℤ) - p := (Finset.mem_filter.mp hγ).2
      linarith
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, hΓ_card, nsmul_eq_mul]
  have hquad_int : 3 * (p : ℤ) ^ 2 < 16 * ((c : ℤ) * ((p : ℤ) - c)) := by
    have h4lo : (p : ℤ) + 1 ≤ 4 * (c : ℤ) := by omega
    have h4hi : 4 * (c : ℤ) ≤ 2 * (p : ℤ) - 2 := by omega
    nlinarith
  have hquad_real : 3 * (p : ℝ) ^ 2 / 16 < (c : ℝ) * ((p : ℝ) - c) := by
    have hq : (3 : ℝ) * (p : ℝ) ^ 2 < 16 * ((c : ℝ) * ((p : ℝ) - c)) := by
      exact_mod_cast hquad_int
    linarith
  have hA_card : (rootFinset f).card = (p - 1) / 2 :=
    (card_rootFinset_and_excessMultiset hdeg hsum).1
  have hcs := abs_sum_sum_legendreSym_le_of_card_eq_half hp2 hA_card Γ
  have hSA_lo : -(Real.sqrt ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) / 4) ≤
      ((∑ γ ∈ Γ, rootLegSum f γ : ℤ) : ℝ) := by
    have hcast : ((∑ γ ∈ Γ, rootLegSum f γ : ℤ) : ℝ) =
        ∑ γ ∈ Γ, ∑ α ∈ rootFinset f, (legendreSym p ((α - γ : ZMod p).val : ℤ) : ℝ) := by
      simp [rootLegSum]
    rw [hcast]
    exact (abs_le.mp hcs).1
  have hsqrt_lt : Real.sqrt ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) < (p : ℝ) ^ 2 / 4 := by
    have hp_real : (23 : ℝ) ≤ p := by exact_mod_cast hp
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [sq_nonneg ((p : ℝ) - 23)]
  have hreal_lt : (p : ℝ) ^ 2 <
      8 * (((excessMultiset f).map (shiftGammaSum Γ)).sum : ℝ) := by
    rw [hswap, hsum_eq, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast]
    linarith
  exact_mod_cast hreal_lt

/-- Produces an element `β'` whose multiplicity in `excessMultiset f` strictly exceeds the
combined multiplicity of all other elements (`main.tex:398–435`). -/
private lemma exists_excess_count_gt_quarter (hp : 23 ≤ p) {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p)
    (hc_lo : p < 4 * f.leadingCoeff.val) (hc_hi : f.leadingCoeff.val ≤ (p - 1) / 2) :
    ∃ β' : ZMod p,
      ((excessMultiset f).filter (· ≠ β')).card < (excessMultiset f).count β' := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  let Γ : Finset (ZMod p) := gammaSubFinset f
  let B : Multiset (ZMod p) := excessMultiset f
  have hB_card : B.card = (p - 1) / 2 := (card_rootFinset_and_excessMultiset hdeg hsum).2
  have h8D : (p : ℤ) ^ 2 < 8 * (B.map (shiftGammaSum Γ)).sum :=
    sq_lt_eight_mul_sum_gammaSubFinset hp hdeg hsum hc_lo hc_hi
  obtain ⟨β', _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (shiftGammaSum Γ) Finset.univ_nonempty
  have hgt_quarter : (p : ℤ) - 1 < 4 * shiftGammaSum Γ β' := by
    by_contra! hle
    have hsum_le : (B.map (shiftGammaSum Γ)).sum ≤ (B.card : ℤ) * shiftGammaSum Γ β' :=
      multiset_sum_le_of_forall_le B (shiftGammaSum Γ) fun β _ ↦ hmax β (Finset.mem_univ β)
    have h2card : (2 : ℤ) * (B.card : ℤ) = (p : ℤ) - 1 := by
      have hB' : 2 * B.card + 1 = p := by omega
      have hB'' : (2 : ℤ) * (B.card : ℤ) + 1 = (p : ℤ) := by exact_mod_cast hB'
      linarith
    have hcard_nonneg : (0 : ℤ) ≤ B.card := Nat.cast_nonneg B.card
    nlinarith
  refine ⟨β', ?_⟩
  by_contra! hle_cnt
  let n₁ : ℕ := B.count β'
  let B' : Multiset (ZMod p) := B.filter (· ≠ β')
  let n₂ : ℕ := B'.card
  have hcnt_sum : n₁ + n₂ = (p - 1) / 2 := by
    have h : B.card = B.count β' + (B.filter (· ≠ β')).card :=
      card_eq_count_add_card_filter_ne B β'
    exact h.symm.trans hB_card
  have h2n : (2 : ℤ) * ((n₁ : ℤ) + (n₂ : ℤ)) = (p : ℤ) - 1 := by
    have h' : 2 * (n₁ + n₂) + 1 = p := by omega
    have h'' : (2 : ℤ) * ((n₁ : ℤ) + (n₂ : ℤ)) + 1 = (p : ℤ) := by exact_mod_cast h'
    linarith
  have hB'_bound : 4 * (B'.map (shiftGammaSum Γ)).sum ≤
      (n₂ : ℤ) * (2 * ((p : ℤ) - 1) - 4 * shiftGammaSum Γ β') := by
    have hpt : ∀ β ∈ B', 4 * shiftGammaSum Γ β ≤
        2 * ((p : ℤ) - 1) - 4 * shiftGammaSum Γ β' := fun β hβ ↦ by
      have hne : β ≠ β' := (Multiset.mem_filter.mp hβ).2
      have h2abs := two_mul_abs_sum_gamma_legendreSym_add_le hp2 Γ hne
      have hle_abs := le_abs_self (shiftGammaSum Γ β + shiftGammaSum Γ β')
      change 2 * |shiftGammaSum Γ β + shiftGammaSum Γ β'| ≤ (p : ℤ) - 1 at h2abs
      linarith
    have h4map : 4 * (B'.map (shiftGammaSum Γ)).sum =
        (B'.map fun β ↦ 4 * shiftGammaSum Γ β).sum := by
      induction B' using Multiset.induction_on with
      | empty => simp
      | cons a N ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        linarith
    rw [h4map]
    exact multiset_sum_le_of_forall_le B' _ hpt
  have hdecomp : (B.map (shiftGammaSum Γ)).sum =
      (n₁ : ℤ) * shiftGammaSum Γ β' + (B'.map (shiftGammaSum Γ)).sum :=
    map_sum_eq_count_mul_add_filter_ne B β' (shiftGammaSum Γ)
  have h4D_le : 4 * (B.map (shiftGammaSum Γ)).sum ≤
      ((n₁ : ℤ) + (n₂ : ℤ)) * ((p : ℤ) - 1) +
        ((n₁ : ℤ) - (n₂ : ℤ)) * (4 * shiftGammaSum Γ β' - ((p : ℤ) - 1)) := by
    linarith
  have hle_cnt' : (n₁ : ℤ) ≤ (n₂ : ℤ) := by exact_mod_cast hle_cnt
  have hterm_nonpos : ((n₁ : ℤ) - (n₂ : ℤ)) * (4 * shiftGammaSum Γ β' - ((p : ℤ) - 1)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  nlinarith

/-- Shows that `(β' - γ | p) = -1` forces the `c` branch and `|count β' - c| ≤ 1`
(`main.tex:435–470`). -/
private lemma neg_shift_branch_and_abs_count_sub_le_one (hp : 23 ≤ p) {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p)
    (hc_hi : f.leadingCoeff.val ≤ (p - 1) / 2) {β' : ZMod p}
    (hmult : ((excessMultiset f).filter (· ≠ β')).card < (excessMultiset f).count β') :
    (∀ γ : ZMod p, legendreSym p ((β' - γ : ZMod p).val : ℤ) = -1 →
        rootLegSum f γ - excessLegSum f γ = (f.leadingCoeff.val : ℤ)) ∧
      |((excessMultiset f).count β' : ℤ) - (f.leadingCoeff.val : ℤ)| ≤ 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  let c : ℕ := f.leadingCoeff.val
  let B : Multiset (ZMod p) := excessMultiset f
  let n₁ : ℕ := B.count β'
  let B' : Multiset (ZMod p) := B.filter (· ≠ β')
  let n₂ : ℕ := B'.card
  have hcards := card_rootFinset_and_excessMultiset hdeg hsum
  have hcnt_sum : n₁ + n₂ = (p - 1) / 2 := by
    have h : B.card = B.count β' + (B.filter (· ≠ β')).card :=
      card_eq_count_add_card_filter_ne B β'
    exact h.symm.trans hcards.2
  have hn₂_lt_n₁ : n₂ < n₁ := hmult
  have h4n₂ : 4 * n₂ < p - 1 := by omega
  have hbranch_neg : ∀ γ : ZMod p, legendreSym p ((β' - γ : ZMod p).val : ℤ) = -1 →
      rootLegSum f γ - excessLegSum f γ = (c : ℤ) := by
    intro γ hleg
    rcases sum_roots_legendreSym_sub_eq_add_or_sub hp2 hdeg hsum γ with h_eq | h_sub
    · exact h_eq
    · exfalso
      have hSB_dec : excessLegSum f γ =
          -(n₁ : ℤ) + (B'.map fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)).sum := by
        have hd := map_sum_eq_count_mul_add_filter_ne B β'
          fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)
        change excessLegSum f γ = _ at hd
        rw [hd, hleg]
        ring
      have hSA_lo : -(((p - 1) / 2 : ℕ) : ℤ) ≤ rootLegSum f γ :=
        (rootLegSum_bounds hdeg hsum γ).1
      have hB'_hi : (B'.map fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)).sum ≤ (n₂ : ℤ) := by
        simpa only [mul_one] using multiset_sum_le_of_forall_le B' _
          fun _ _ ↦ (abs_legendreSym_le_one (p := p) _).2
      change rootLegSum f γ - excessLegSum f γ = (c : ℤ) - p at h_sub
      omega
  refine ⟨hbranch_neg, ?_⟩
  let Γ_neg : Finset (ZMod p) := Finset.univ.filter fun γ : ZMod p ↦
    legendreSym p ((β' - γ : ZMod p).val : ℤ) = -1
  have hΓ_neg_card : Γ_neg.card = (p - 1) / 2 := card_filter_legendreSym_sub_eq_neg_one hp2 β'
  have hβ'_mem_B : β' ∈ B := Multiset.count_pos.mp (by omega : 0 < n₁)
  have hβ'_not_root : ∀ α ∈ rootFinset f, α ≠ β' := by
    intro α hα hEq
    subst hEq
    exact not_mem_excessMultiset_of_eval_eq_zero (Finset.mem_filter.mp hα).2 hβ'_mem_B
  let S_B' : ZMod p → ℤ := fun γ ↦ (B'.map fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)).sum
  have hpt_neg : ∀ γ ∈ Γ_neg, rootLegSum f γ - S_B' γ = (c : ℤ) - (n₁ : ℤ) := fun γ hγ ↦ by
    have hleg : legendreSym p ((β' - γ : ZMod p).val : ℤ) = -1 := (Finset.mem_filter.mp hγ).2
    have hbr := hbranch_neg γ hleg
    have hd := map_sum_eq_count_mul_add_filter_ne B β'
      fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)
    change excessLegSum f γ = (n₁ : ℤ) * _ + S_B' γ at hd
    rw [hleg] at hd
    linarith
  have hsum_id : (((p - 1) / 2 : ℕ) : ℤ) * ((c : ℤ) - (n₁ : ℤ)) =
      (∑ γ ∈ Γ_neg, rootLegSum f γ) - ∑ γ ∈ Γ_neg, S_B' γ := by
    have hs := Finset.sum_congr (rfl : Γ_neg = Γ_neg) hpt_neg
    rw [Finset.sum_sub_distrib, Finset.sum_const, hΓ_neg_card, nsmul_eq_mul] at hs
    exact hs.symm
  have habs_A : |∑ γ ∈ Γ_neg, rootLegSum f γ| ≤ (((p - 1) / 2 : ℕ) : ℤ) := by
    have hcomm : ∑ γ ∈ Γ_neg, rootLegSum f γ =
        ∑ α ∈ rootFinset f, ∑ γ ∈ Γ_neg, legendreSym p ((α - γ : ZMod p).val : ℤ) :=
      Finset.sum_comm
    rw [hcomm]
    calc
      |∑ α ∈ rootFinset f, ∑ γ ∈ Γ_neg, legendreSym p ((α - γ : ZMod p).val : ℤ)|
        ≤ ∑ α ∈ rootFinset f, |∑ γ ∈ Γ_neg, legendreSym p ((α - γ : ZMod p).val : ℤ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _α ∈ rootFinset f, (1 : ℤ) := Finset.sum_le_sum fun α hα ↦
            abs_sum_filter_neg_one_legendreSym_sub_le_one hp2 (hβ'_not_root α hα)
      _ = (((p - 1) / 2 : ℕ) : ℤ) := by
            rw [Finset.sum_const, hcards.1, nsmul_eq_mul, mul_one]
  have habs_B' : |∑ γ ∈ Γ_neg, S_B' γ| ≤ (n₂ : ℤ) := by
    have hcomm : ∑ γ ∈ Γ_neg, S_B' γ =
        (B'.map fun β ↦ ∑ γ ∈ Γ_neg, legendreSym p ((β - γ : ZMod p).val : ℤ)).sum :=
      sum_finset_multiset_map_comm Γ_neg B' fun γ β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)
    rw [hcomm]
    simpa only [mul_one] using abs_multiset_sum_le_of_forall_abs_le B' _ fun β hβ ↦
      abs_sum_filter_neg_one_legendreSym_sub_le_one hp2 (Multiset.mem_filter.mp hβ).2
  have habs_prod : (((p - 1) / 2 : ℕ) : ℤ) * |(n₁ : ℤ) - (c : ℤ)| ≤
      (((p - 1) / 2 : ℕ) : ℤ) + (n₂ : ℤ) := by
    have htri := abs_sub (∑ γ ∈ Γ_neg, rootLegSum f γ) (∑ γ ∈ Γ_neg, S_B' γ)
    rw [← hsum_id, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm] at htri
    linarith
  by_contra! hgt1
  have hge2 : 2 ≤ |(n₁ : ℤ) - (c : ℤ)| := by exact_mod_cast Int.add_one_le_of_lt hgt1
  have hhalf_pos : (0 : ℤ) < (((p - 1) / 2 : ℕ) : ℤ) := by omega
  have h2n₂ : 2 * (n₂ : ℤ) < (((p - 1) / 2 : ℕ) : ℤ) := by
    have h' : 2 * n₂ < (p - 1) / 2 := by omega
    exact_mod_cast h'
  nlinarith

/-- Deduces `f.leadingCoeff.val = (p - 1) / 2` and exhibits `β'` with multiplicity at least
`(p - 3) / 2` in the `c` branch whenever `p < 4 * c` and `c ≤ (p - 1) / 2`
(`main.tex:471–500`). -/
private lemma half_sub_one_and_branch_of_gt_quarter (hp : 23 ≤ p) {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p)
    (hc_lo : p < 4 * f.leadingCoeff.val) (hc_hi : f.leadingCoeff.val ≤ (p - 1) / 2) :
    f.leadingCoeff.val = (p - 1) / 2 ∧
      ∃ β' : ZMod p, (p - 3) / 2 ≤ (excessMultiset f).count β' ∧
        rootLegSum f β' - excessLegSum f β' = (f.leadingCoeff.val : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  obtain ⟨β', hmult⟩ := exists_excess_count_gt_quarter hp hdeg hsum hc_lo hc_hi
  obtain ⟨hneg_br, habs_cnt⟩ :=
    neg_shift_branch_and_abs_count_sub_le_one hp hdeg hsum hc_hi hmult
  let c : ℕ := f.leadingCoeff.val
  let B : Multiset (ZMod p) := excessMultiset f
  let n₁ : ℕ := B.count β'
  let B' : Multiset (ZMod p) := B.filter (· ≠ β')
  let n₂ : ℕ := B'.card
  have hcnt_sum : n₁ + n₂ = (p - 1) / 2 := by
    have h : B.card = B.count β' + (B.filter (· ≠ β')).card :=
      card_eq_count_add_card_filter_ne B β'
    have hB := (card_rootFinset_and_excessMultiset hdeg hsum).2
    exact h.symm.trans hB
  let Γ_pos : Finset (ZMod p) := Finset.univ.filter fun γ : ZMod p ↦
    legendreSym p ((β' - γ : ZMod p).val : ℤ) = 1
  let Γ_plus : Finset (ZMod p) := Finset.univ.filter fun γ : ZMod p ↦
    legendreSym p ((β' - γ : ZMod p).val : ℤ) = 1 ∧
      rootLegSum f γ - excessLegSum f γ = (c : ℤ)
  have hΓ_pos_card : Γ_pos.card = (p - 1) / 2 := card_filter_legendreSym_sub_eq_one hp2 β'
  have hΓ_sub_card : (gammaSubFinset f).card = c := card_gamma_eq_leadingCoeff_val hp2 hdeg hsum
  have hSB_pos_of_mem : ∀ γ ∈ Γ_plus, 1 ≤ excessLegSum f γ := fun γ hγ ↦ by
    have hleg : legendreSym p ((β' - γ : ZMod p).val : ℤ) = 1 := (Finset.mem_filter.mp hγ).2.1
    have hd : excessLegSum f γ =
        (n₁ : ℤ) * legendreSym p ((β' - γ : ZMod p).val : ℤ) +
          (B'.map fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)).sum :=
      map_sum_eq_count_mul_add_filter_ne B β' fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)
    have hB'_lo : -(n₂ : ℤ) ≤ (B'.map fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)).sum := by
      simpa only [mul_neg_one] using multiset_sum_ge_of_forall_ge B' _
        fun _ _ ↦ (abs_legendreSym_le_one (p := p) _).1
    rw [hd, hleg, mul_one]
    have hn₂_lt : n₂ < n₁ := hmult
    omega
  have hSA_gt_of_mem : ∀ γ ∈ Γ_plus, (p : ℤ) - 1 < 4 * rootLegSum f γ := fun γ hγ ↦ by
    have hbr : rootLegSum f γ - excessLegSum f γ = (c : ℤ) := (Finset.mem_filter.mp hγ).2.2
    have h1 := hSB_pos_of_mem γ hγ
    omega
  have hΓ_plus_le_one : Γ_plus.card ≤ 1 := Finset.card_le_one.mpr fun γ₁ h₁ γ₂ h₂ ↦
    eq_of_four_mul_sum_legendreSym_gt hp2 (rootFinset f)
      (hSA_gt_of_mem γ₁ h₁) (hSA_gt_of_mem γ₂ h₂)
  have hsub_in_pos : ∀ γ ∈ gammaSubFinset f, γ ≠ β' → γ ∈ Γ_pos := fun γ hγ hne ↦ by
    have hbr : rootLegSum f γ - excessLegSum f γ = (c : ℤ) - p := (Finset.mem_filter.mp hγ).2
    have hnz : (((β' - γ : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by
      simpa [sub_eq_zero] using Ne.symm hne
    rcases legendreSym.eq_one_or_neg_one p hnz with h1 | hm1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ γ, h1⟩
    · exfalso
      have hc_eq := hneg_br γ hm1
      omega
  have hβ'_not_sub : β' ∉ gammaSubFinset f := by
    intro hβ'_in
    have hpart : Γ_pos = (gammaSubFinset f).erase β' ∪ Γ_plus := by
      ext γ
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Γ_pos, Γ_plus, gammaSubFinset]
      constructor
      · intro h1
        have hne : γ ≠ β' := by rintro rfl; simp at h1
        rcases sum_roots_legendreSym_sub_eq_add_or_sub hp2 hdeg hsum γ with h_eq | h_sub
        · exact Or.inr ⟨h1, h_eq⟩
        · exact Or.inl ⟨hne, h_sub⟩
      · rintro (⟨hne, h_sub⟩ | ⟨h1, _⟩)
        · exact (Finset.mem_filter.mp
            (hsub_in_pos γ (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, h_sub⟩) hne)).2
        · exact h1
    have hdisj : Disjoint ((gammaSubFinset f).erase β') Γ_plus := by
      rw [Finset.disjoint_left]
      intro γ h1 h2
      have e1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).2
      have e2 := (Finset.mem_filter.mp h2).2.2
      omega
    have hcard_union : Γ_pos.card = ((gammaSubFinset f).erase β').card + Γ_plus.card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    rw [Finset.card_erase_of_mem hβ'_in, hΓ_sub_card, hΓ_pos_card] at hcard_union
    have hc_eq_half : c = (p - 1) / 2 := by omega
    have hplus_eq_one : Γ_plus.card = 1 := by omega
    obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (by omega : 0 < Γ_plus.card)
    have hSB1 := hSB_pos_of_mem γ₀ hγ₀
    have hbr0 : rootLegSum f γ₀ - excessLegSum f γ₀ = (c : ℤ) := (Finset.mem_filter.mp hγ₀).2.2
    have hSA_hi := (rootLegSum_bounds hdeg hsum γ₀).2
    omega
  have hβ'_br : rootLegSum f β' - excessLegSum f β' = (c : ℤ) := by
    rcases sum_roots_legendreSym_sub_eq_add_or_sub hp2 hdeg hsum β' with h_eq | h_sub
    · exact h_eq
    · exfalso
      exact hβ'_not_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ β', h_sub⟩)
  have hpart : Γ_pos = gammaSubFinset f ∪ Γ_plus := by
    ext γ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Γ_pos, Γ_plus,
      gammaSubFinset]
    constructor
    · intro h1
      rcases sum_roots_legendreSym_sub_eq_add_or_sub hp2 hdeg hsum γ with h_eq | h_sub
      · exact Or.inr ⟨h1, h_eq⟩
      · exact Or.inl h_sub
    · rintro (h_sub | ⟨h1, _⟩)
      · have hmem : γ ∈ gammaSubFinset f := Finset.mem_filter.mpr ⟨Finset.mem_univ γ, h_sub⟩
        have hne : γ ≠ β' := fun hEq ↦ hβ'_not_sub (hEq ▸ hmem)
        exact (Finset.mem_filter.mp (hsub_in_pos γ hmem hne)).2
      · exact h1
  have hdisj : Disjoint (gammaSubFinset f) Γ_plus := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2.2
    omega
  have hcard_union : (p - 1) / 2 = c + Γ_plus.card := by
    rw [← hΓ_pos_card, hpart, Finset.card_union_of_disjoint hdisj, hΓ_sub_card]
  have hplus_zero : Γ_plus.card = 0 := by
    by_contra hne0
    have hplus_one : Γ_plus.card = 1 := by omega
    obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (by omega : 0 < Γ_plus.card)
    have hγ₀_ne : γ₀ ≠ β' := by
      rintro rfl
      have h1 := (Finset.mem_filter.mp hγ₀).2.1
      simp at h1
    have hSB_β' : -2 ≤ excessLegSum f β' := by
      have hd : excessLegSum f β' =
          (n₁ : ℤ) * legendreSym p ((β' - β' : ZMod p).val : ℤ) +
            (B'.map fun β ↦ legendreSym p ((β - β' : ZMod p).val : ℤ)).sum :=
        map_sum_eq_count_mul_add_filter_ne B β' fun β ↦ legendreSym p ((β - β' : ZMod p).val : ℤ)
      have h0 : legendreSym p ((β' - β' : ZMod p).val : ℤ) = 0 := by simp
      have hB'_lo : -(n₂ : ℤ) ≤
          (B'.map fun β ↦ legendreSym p ((β - β' : ZMod p).val : ℤ)).sum := by
        simpa only [mul_neg_one] using multiset_sum_ge_of_forall_ge B' _
          fun _ _ ↦ (abs_legendreSym_le_one (p := p) _).1
      rw [hd, h0, mul_zero, zero_add]
      have habs := abs_le.mp habs_cnt
      have hn₂_bound : (n₂ : ℤ) ≤ 2 := by
        have hcnt_le : n₁ + n₂ = (p - 1) / 2 := hcnt_sum
        have hc_le : c ≤ (p - 1) / 2 := hc_hi
        have hcard_p : (p - 1) / 2 = c + 1 := by omega
        have h1 : (n₁ : ℤ) - (c : ℤ) ≤ 1 := habs.2
        have h2 : -1 ≤ (n₁ : ℤ) - (c : ℤ) := habs.1
        omega
      linarith
    have hSA_β' : (p : ℤ) - 1 < 4 * rootLegSum f β' := by omega
    exact hγ₀_ne (eq_of_four_mul_sum_legendreSym_gt hp2 (rootFinset f)
      (hSA_gt_of_mem γ₀ hγ₀) hSA_β')
  have hc_final : c = (p - 1) / 2 := by omega
  have habs := abs_le.mp habs_cnt
  exact ⟨hc_final, β', by omega, hβ'_br⟩

/-- For primes `23 ≤ p`, if `f : Polynomial (ZMod p)` has degree `(p - 1) / 2`, range sum `p`, and
`f.leadingCoeff = ((p - 1) / 2 : ZMod p)`, then some element `β' : ZMod p` appears in
`excessMultiset f` with multiplicity at least `(p - 3) / 2` and realizes the `f.leadingCoeff.val`
branch of the shifted Legendre sum identity. -/
theorem exists_excess_high_mult_of_leadingCoeff_eq_half_sub_one (hp : 23 ≤ p)
    {f : Polynomial (ZMod p)} (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p)
    (hlc : f.leadingCoeff = (((p - 1) / 2 : ℕ) : ZMod p)) :
    ∃ β' : ZMod p, (p - 3) / 2 ≤ (excessMultiset f).count β' ∧
      (∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0),
          legendreSym p ((α - β' : ZMod p).val : ℤ)) -
        ((excessMultiset f).map fun β ↦ legendreSym p ((β - β' : ZMod p).val : ℤ)).sum =
          (f.leadingCoeff.val : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have hc_val : f.leadingCoeff.val = (p - 1) / 2 := by
    rw [hlc, ZMod.val_natCast_of_lt (by omega : (p - 1) / 2 < p)]
  exact (half_sub_one_and_branch_of_gt_quarter hp hdeg hsum (by omega) (by omega)).2

private lemma leadingCoeff_eq_one_or_half_of_val_le_half (hp : 23 ≤ p) {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p)
    (hle : f.leadingCoeff.val ≤ (p - 1) / 2) :
    f.leadingCoeff = 1 ∨ f.leadingCoeff = (((p - 1) / 2 : ℕ) : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp only [natDegree_zero] at hdeg
    omega
  have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hc_pos : 1 ≤ f.leadingCoeff.val := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    exact hlc_ne (by rw [← ZMod.natCast_zmod_val f.leadingCoeff, h0, Nat.cast_zero])
  rcases eq_or_lt_of_le hc_pos with hc1 | hc2
  · left
    rw [← ZMod.natCast_zmod_val f.leadingCoeff, ← hc1, Nat.cast_one]
  · rcases le_or_gt (4 * f.leadingCoeff.val) p with hc4 | hc_gt
    · exact False.elim (not_two_le_and_four_mul_le hp2 hdeg hsum hc2 hc4)
    · right
      have hc_half := (half_sub_one_and_branch_of_gt_quarter hp hdeg hsum hc_gt hle).1
      rw [← ZMod.natCast_zmod_val f.leadingCoeff, hc_half]

/-- For primes `23 ≤ p`, any polynomial `f : Polynomial (ZMod p)` of degree `(p - 1) / 2` with
`polyRangeSum f = p` has leading coefficient in `{1, (p - 1) / 2, (p + 1) / 2, -1}`. -/
theorem leadingCoeff_mem_of_natDegree_eq_half_sub_one (hp : 23 ≤ p) {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p) :
    f.leadingCoeff = 1 ∨ f.leadingCoeff = (((p - 1) / 2 : ℕ) : ZMod p) ∨
      f.leadingCoeff = (((p + 1) / 2 : ℕ) : ZMod p) ∨ f.leadingCoeff = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  rcases le_or_gt f.leadingCoeff.val ((p - 1) / 2) with hle | hgt
  · rcases leadingCoeff_eq_one_or_half_of_val_le_half hp hdeg hsum hle with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · obtain ⟨a, hleg⟩ := exists_legendreSym_val_eq_neg_one hp2
    obtain ⟨hg_deg, hg_sum, hg_lc⟩ := comp_C_mul_X_of_legendreSym_eq_neg_one hp2 hdeg hsum hleg
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp only [natDegree_zero] at hdeg
      omega
    have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
    have hlc_lt : f.leadingCoeff.val < p := ZMod.val_lt f.leadingCoeff
    have hg_le : (f.comp (C a * X)).leadingCoeff.val ≤ (p - 1) / 2 := by
      rw [hg_lc, ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ (hlc_ne h).elim]
      omega
    rcases leadingCoeff_eq_one_or_half_of_val_le_half hp hg_deg hg_sum hg_le with hg1 | hg2
    · right; right; right
      rw [hg_lc] at hg1
      linear_combination -hg1
    · right; right; left
      rw [hg_lc] at hg2
      have hsum_p : (((p - 1) / 2 : ℕ) : ZMod p) + (((p + 1) / 2 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show (p - 1) / 2 + (p + 1) / 2 = p by omega, ZMod.natCast_self]
      have hneg_half : -(((p - 1) / 2 : ℕ) : ZMod p) = (((p + 1) / 2 : ℕ) : ZMod p) :=
        neg_eq_of_add_eq_zero_right hsum_p
      calc
        f.leadingCoeff = -(-f.leadingCoeff) := (neg_neg _).symm
        _ = -(((p - 1) / 2 : ℕ) : ZMod p) := by rw [hg2]
        _ = (((p + 1) / 2 : ℕ) : ZMod p) := hneg_half

end LeadingCoeffClassification

section Benchmarks

private lemma sum_val_twelve_eleven_zmod23 :
    ∑ x : ZMod 23, (12 * (x ^ 11 + 1)).val = 23 ∧
      ∑ x : ZMod 23, (11 * (x ^ 11 - 1)).val = 23 := by
  decide

private lemma zmod23_twelve_eleven_ne_zero :
    (12 : ZMod 23) ≠ 0 ∧ (11 : ZMod 23) ≠ 0 := by
  decide

/-- Concrete benchmark on `ZMod 23` (`p = 23` boundary): `12 * (X ^ 11 + 1)` and
`11 * (X ^ 11 - 1)` both have degree `11 = (23 - 1) / 2` and range sum `23`, instantiating both
`leadingCoeff_mem_of_natDegree_eq_half_sub_one` and
`exists_excess_high_mult_of_leadingCoeff_eq_half_sub_one`. -/
example :
    have : Fact (Nat.Prime 23) := ⟨by decide⟩
    let f₁ : Polynomial (ZMod 23) := C 12 * (X ^ 11 + 1)
    let f₂ : Polynomial (ZMod 23) := C 11 * (X ^ 11 - 1)
    (f₁.leadingCoeff = 1 ∨ f₁.leadingCoeff = 11 ∨ f₁.leadingCoeff = 12 ∨
        f₁.leadingCoeff = -1) ∧
      ∃ β' : ZMod 23, 10 ≤ (excessMultiset f₂).count β' ∧
        (∑ α ∈ Finset.univ.filter (fun x : ZMod 23 ↦ f₂.eval x = 0),
            legendreSym 23 ((α - β' : ZMod 23).val : ℤ)) -
          ((excessMultiset f₂).map fun β ↦ legendreSym 23 ((β - β' : ZMod 23).val : ℤ)).sum =
            (f₂.leadingCoeff.val : ℤ) := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  let f₁ : Polynomial (ZMod 23) := C 12 * (X ^ 11 + 1)
  let f₂ : Polynomial (ZMod 23) := C 11 * (X ^ 11 - 1)
  have hf₁_sum : polyRangeSum f₁ = 23 := by
    rw [polyRangeSum_def]
    simp only [f₁, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one]
    exact sum_val_twelve_eleven_zmod23.1
  have hf₂_sum : polyRangeSum f₂ = 23 := by
    rw [polyRangeSum_def]
    simp only [f₂, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one]
    exact sum_val_twelve_eleven_zmod23.2
  have hmon₁ : (X ^ 11 + 1 : Polynomial (ZMod 23)).Monic :=
    monic_X_pow_add_C 1 (by decide : 11 ≠ 0)
  have hmon₂ : (X ^ 11 - 1 : Polynomial (ZMod 23)).Monic := by
    simpa only [sub_eq_add_neg, C_1, map_neg] using
      monic_X_pow_add_C (-1 : ZMod 23) (by decide : 11 ≠ 0)
  have hf₁_deg : f₁.natDegree = (23 - 1) / 2 := by
    dsimp only [f₁]
    rw [natDegree_C_mul zmod23_twelve_eleven_ne_zero.1]
    simpa only [C_1] using natDegree_X_pow_add_C (n := 11) (r := (1 : ZMod 23))
  have hf₂_deg : f₂.natDegree = (23 - 1) / 2 := by
    dsimp only [f₂]
    rw [natDegree_C_mul zmod23_twelve_eleven_ne_zero.2, sub_eq_add_neg]
    simpa only [C_1, map_neg] using natDegree_X_pow_add_C (n := 11) (r := (-1 : ZMod 23))
  have hf₂_lc : f₂.leadingCoeff = (((23 - 1) / 2 : ℕ) : ZMod 23) := by
    dsimp only [f₂]
    rw [leadingCoeff_mul, leadingCoeff_C, hmon₂.leadingCoeff, mul_one]
    norm_num
  have hmem := leadingCoeff_mem_of_natDegree_eq_half_sub_one (by decide : 23 ≤ 23) hf₁_deg hf₁_sum
  have hex := exists_excess_high_mult_of_leadingCoeff_eq_half_sub_one (by decide : 23 ≤ 23)
    hf₂_deg hf₂_sum hf₂_lc
  exact ⟨hmem, hex⟩

end Benchmarks

end Papers.arxiv_2409_03413


