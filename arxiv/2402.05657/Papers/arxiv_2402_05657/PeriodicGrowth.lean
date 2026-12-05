module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Renard, Michel Rigo, Markus A.
   Whiteland, "q-Parikh matrices and q-deformed binomial coefficients of words",
   arXiv:2402.05657, https://arxiv.org/abs/2402.05657, DOI:
   https://doi.org/10.1016/j.disc.2024.114381. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2402_05657.PrefixSeries

/-!
# Periodic Growth and Vanishing of $q$-Binomial Series Coefficients (`arXiv:2402.05657`)

This module formalizes under standard Lean axioms Section 3.3 of Renard, Rigo, and Whiteland
(*$q$-Parikh matrices and $q$-deformed binomial coefficients of words*, `arXiv:2402.05657`),
analyzing the exact polynomial growth order and vanishing residue classes of the coefficients
$c_n = [q^n]\mathfrak{s}_{\mathbf{u}, z}(q)$ for a periodic left-infinite word
$\mathbf{u} = \cdots uuu$:

1. **Sharp upper growth bound (`coeff_qBinSeries_le_pow_sub_one`,
   `isBigO_coeff_qBinSeries_periodic`)**: for every left-infinite word $\mathbf{x}$ and non-empty
   word $z$, $[q^i]\mathfrak{s}_{\mathbf{x}, z} \le (i + \binom{|z|}{2} + 1)^{|z|-1}$, so
   $i \mapsto [q^i]\mathfrak{s}_{\mathbf{u}, z}$ lies in $O(i^{|z|-1})$.
2. **Admissible suffix-length tuples (`IsSuffixTuple`)**: factorizations
   $u = p_j z_j s_j$ with $|s_j| = t_j$ for the right-to-left letters of $z$, their index-wise
   characterization, decidability, and existence criterion $\forall a \in z,\, a \in u$.
3. **Exponent decomposition and distinct-copy occurrences (`eq_exponent_form`,
   `claim_distinct_copies`)**: expressing the weight $n$ of any occurrence of $z$ via copy numbers
   $m_j$ and suffix lengths $t_j$ as
   $n = \sum_j t_j + (|u|-1)\binom{|z|}{2} + |u|\sum_j (m_j - j)$, and proving that for
   $n \ge |z|(|u|-1) + (|u|-1)\binom{|z|}{2}$ every non-zero $[q^n]\binom{u^{n+|z|}}{z}_q$ admits
   an occurrence of $z$ in $u^{n+|z|}$ whose letters lie in pairwise distinct copies of $u$.
4. **Modulo-$|u|$ congruence criterion and growth dichotomy (`HasAdmissibleResidue`,
   `thm_periodic_growth_dichotomy`)**: exact vanishing of $[q^n]\mathfrak{s}_{\mathbf{u}, z}$
   whenever $n \not\equiv \sum_j t_j - \binom{|z|}{2} \pmod{|u|}$ for all admissible tuples $t$,
   eventual non-vanishing iff `HasAdmissibleResidue u z n`, and the $\Theta(i^{|z|-1})$ vs.
   vanishing dichotomy along every residue class $r + i|u|$ ($0 \le r < |u|$).
5. **Worked vanishing and linear-growth example (`u = 0110`, `z = 01`)**: classifying the four
   admissible suffix pairs $(1,0), (1,3), (2,0), (2,3)$, proving
   $[q^{2+4n}]\mathfrak{s}_{(0110)^\omega, 01} = 0$ for all $n$, and establishing $\Theta(i)$
   growth along the residue classes $r \in \{0, 1, 3\}$ modulo $4$.

## Main declarations

- `Papers.arxiv_2402_05657.coeff_qBinSeries_le_pow_sub_one`,
  `Papers.arxiv_2402_05657.isBigO_coeff_qBinSeries_pow_sub_one`,
  `Papers.arxiv_2402_05657.isBigO_coeff_qBinSeries_periodic`:
  combinatorial upper bound of degree $|z|-1$ and $O(i^{|z|-1})$ asymptotics.
- `Papers.arxiv_2402_05657.IsSuffixTuple`, `isSuffixTuple_def`, `isSuffixTuple_iff_getElem`,
  `isSuffixTuple_iff_periodicLeftWord`, `exists_isSuffixTuple_iff_subset`:
  admissible suffix-length tuples and their characterizations.
- `Papers.arxiv_2402_05657.eq_exponent_form`, `eq_exponent_form_nat`,
  `eq_exponent_form_subwordEmbedding`, `claim_distinct_copies`:
  exact exponent formula and distinct-copy subword occurrence theorem.
- `Papers.arxiv_2402_05657.HasAdmissibleResidue`, `hasAdmissibleResidue_def`,
  `coeff_qBinSeries_periodic_eq_zero_of_not_hasAdmissibleResidue`,
  `eventually_coeff_qBinSeries_periodic_ne_zero_iff`,
  `isTheta_coeff_qBinSeries_periodic_of_hasAdmissibleResidue`,
  `thm_periodic_growth_dichotomy`:
  modulo-$|u|$ congruence criterion, exact vanishing, eventual non-vanishing, and
  $\Theta(i^{|z|-1})$ dichotomy.
- `Papers.arxiv_2402_05657.isSuffixTuple_0110_01_iff`,
  `Papers.arxiv_2402_05657.not_hasAdmissibleResidue_0110_01_two`,
  `Papers.arxiv_2402_05657.coeff_qBinSeries_0110_01_two_add_four_mul`,
  `Papers.arxiv_2402_05657.hasAdmissibleResidue_0110_01_zero`,
  `Papers.arxiv_2402_05657.hasAdmissibleResidue_0110_01_one`,
  `Papers.arxiv_2402_05657.hasAdmissibleResidue_0110_01_three`,
  `Papers.arxiv_2402_05657.isTheta_coeff_qBinSeries_0110_01_of_mem`:
  worked benchmark example for $u = 0110$ and $z = 01$.

## Source correspondence

- `parikh.tex`:
  - Section 3.3 (lines 1023–1032, Upper growth bound Lemma):
    `coeff_qBinSeries_le_pow_sub_one`, `isBigO_coeff_qBinSeries_pow_sub_one`,
    `isBigO_coeff_qBinSeries_periodic`.
  - Section 3.3 (lines 1034–1036, Growth dichotomy Theorem):
    `isTheta_coeff_qBinSeries_periodic_of_hasAdmissibleResidue`,
    `eventually_coeff_qBinSeries_periodic_eq_zero_iff`,
    `isTheta_coeff_qBinSeries_periodic_iff`, `thm_periodic_growth_dichotomy`,
    `periodic_growth_or`.
  - Section 3.3 (`\label{eq:ups-bis}`, lines 1040–1046):
    `IsSuffixTuple`, `isSuffixTuple_def`, `isSuffixTuple_iff_getElem`,
    `isSuffixTuple_iff_periodicLeftWord`, `exists_isSuffixTuple_iff_subset`,
    `qBinomial_replicate_flatten_eq_zero_of_not_exists_isSuffixTuple`.
  - Section 3.3 (Claim & `\label{eq:exponent-form}`, lines 1048–1066):
    `eq_exponent_form`, `eq_exponent_form_nat`, `eq_exponent_form_subwordEmbedding`,
    `claim_distinct_copies`.
  - Section 3.3 (lines 1068–1082, Lower bound and congruence characterization):
    `HasAdmissibleResidue`, `hasAdmissibleResidue_def`, `hasAdmissibleResidue_iff_exists_fin`,
    `coeff_qBinSeries_periodic_eq_zero_of_not_hasAdmissibleResidue`,
    `eventually_coeff_qBinSeries_periodic_ne_zero_iff`,
    `eventually_atTop_coeff_qBinSeries_periodic_ne_zero_iff`.
  - Section 3.3 (`\label{rem:vanish}`, lines 1084–1086):
    `isSuffixTuple_0110_01_iff`, `not_hasAdmissibleResidue_0110_01_two`,
    `hasAdmissibleResidue_0110_01_zero`, `hasAdmissibleResidue_0110_01_one`,
    `hasAdmissibleResidue_0110_01_three`, `hasAdmissibleResidue_0110_01_iff`,
    `coeff_qBinSeries_0110_01_two_add_four_mul`, `isTheta_coeff_qBinSeries_0110_01_of_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05657

/-! ### Sharp $O(i^{|z|-1})$ upper growth bound -/

section UpperGrowthBound

/-- Sharp combinatorial upper bound $[q^i]\mathfrak{s}_{\mathbf{x}, z} \le
(i + \binom{|z|}{2} + 1)^{|z|-1}$ for every left-infinite word $\mathbf{x}$ and non-empty finite
word $z$: fixing the first $|z|-1$ positions in an occurrence of $\widetilde{z}$ uniquely
determines the last position via the fixed sum $i + \binom{|z|}{2}$. -/
theorem coeff_qBinSeries_le_pow_sub_one {α : Type*} [DecidableEq α] (x : ℕ → α) {z : List α}
    (hz : z ≠ []) (i : ℕ) :
    (qBinSeries x z).coeff i ≤ (i + z.length.choose 2 + 1) ^ (z.length - 1) := by
  classical
  rw [coeff_qBinSeries_eq_orderedSumCount, Computability.orderedSumCount_def]
  set M := i + z.length.choose 2
  set m := z.length - 1
  have hlen : m + 1 = z.reverse.length := by
    have hpos : 0 < z.length := List.length_pos_iff.mpr hz
    simp only [List.length_reverse, m]
    omega
  let iso : Fin (m + 1) ≃o Fin z.reverse.length := Fin.castOrderIso hlen
  let S := { e : Fin z.reverse.length ↪o Fin (M + 1) //
    (∀ j, x (e j) = z.reverse[j]) ∧ (∑ j, (e j : ℕ)) = M }
  let φ : S → (Fin m → Fin (M + 1)) := fun s j ↦ s.1 (iso j.castSucc)
  have hφ : Function.Injective φ := by
    rintro ⟨e₁, _, hsum₁⟩ ⟨e₂, _, hsum₂⟩ h
    ext1
    have hcast : ∀ j : Fin m, e₁ (iso j.castSucc) = e₂ (iso j.castSucc) := fun j ↦ congrFun h j
    have heq_sum₁ : (∑ k : Fin (m + 1), (e₁ (iso k) : ℕ)) = M :=
      (Fintype.sum_equiv iso.toEquiv (fun k ↦ (e₁ (iso k) : ℕ)) (fun r ↦ (e₁ r : ℕ))
        fun _ ↦ rfl).trans hsum₁
    have heq_sum₂ : (∑ k : Fin (m + 1), (e₂ (iso k) : ℕ)) = M :=
      (Fintype.sum_equiv iso.toEquiv (fun k ↦ (e₂ (iso k) : ℕ)) (fun r ↦ (e₂ r : ℕ))
        fun _ ↦ rfl).trans hsum₂
    rw [Fin.sum_univ_castSucc] at heq_sum₁ heq_sum₂
    have hinit : (∑ j : Fin m, (e₁ (iso j.castSucc) : ℕ)) =
        ∑ j : Fin m, (e₂ (iso j.castSucc) : ℕ) :=
      Finset.sum_congr rfl fun j _ ↦ congrArg Fin.val (hcast j)
    have hlast : e₁ (iso (Fin.last m)) = e₂ (iso (Fin.last m)) :=
      Fin.ext (by omega)
    have hall : ∀ k : Fin (m + 1), e₁ (iso k) = e₂ (iso k) :=
      Fin.lastCases hlast hcast
    exact RelEmbedding.ext fun r ↦ by
      simpa using hall (iso.symm r)
  calc Fintype.card S ≤ Fintype.card (Fin m → Fin (M + 1)) :=
        Fintype.card_le_of_injective φ hφ
    _ = (M + 1) ^ m := by simp

/-- For every left-infinite word $\mathbf{x}$ and non-empty finite word $z$, the coefficient
sequence $i \mapsto [q^i]\mathfrak{s}_{\mathbf{x}, z}$ satisfies
$[q^i]\mathfrak{s}_{\mathbf{x}, z} = O(i^{|z|-1})$. -/
theorem isBigO_coeff_qBinSeries_pow_sub_one {α : Type*} [DecidableEq α] (x : ℕ → α) {z : List α}
    (hz : z ≠ []) :
    (fun i : ℕ ↦ ((qBinSeries x z).coeff i : ℝ)) =O[Filter.atTop]
      fun i : ℕ ↦ (i : ℝ) ^ (z.length - 1) := by
  set d := z.length - 1
  set C := z.length.choose 2 + 1
  refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ d) ?_
  filter_upwards [Filter.eventually_ge_atTop C] with i hi
  have hnat : (qBinSeries x z).coeff i ≤ 2 ^ d * i ^ d := by
    calc (qBinSeries x z).coeff i ≤ (i + z.length.choose 2 + 1) ^ d :=
          coeff_qBinSeries_le_pow_sub_one x hz i
      _ ≤ (2 * i) ^ d := Nat.pow_le_pow_left (by omega) d
      _ = 2 ^ d * i ^ d := Nat.mul_pow 2 i d
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg i) d)]
  exact_mod_cast hnat

/-- For every non-empty finite word $u$ and non-empty word $z$, the coefficient sequence of the
periodic limit series $\mathfrak{s}_{\mathbf{u}, z}$ lies in $O(i^{|z|-1})$. -/
theorem isBigO_coeff_qBinSeries_periodic {α : Type*} [DecidableEq α] {u z : List α}
    (hu : u ≠ []) (hz : z ≠ []) :
    (fun i : ℕ ↦ ((qBinSeries (periodicLeftWord u hu) z).coeff i : ℝ)) =O[Filter.atTop]
      fun i : ℕ ↦ (i : ℝ) ^ (z.length - 1) :=
  isBigO_coeff_qBinSeries_pow_sub_one (periodicLeftWord u hu) hz

end UpperGrowthBound

/-! ### Admissible suffix-length tuples -/

section SuffixTuples

/-- A tuple $t : \mathrm{Fin}\,|z| \to \mathbb{N}$ is an admissible suffix-length tuple for
$(u, z)$ if for each $0$-indexed position $j$ from the right of $z$ (matching $\widetilde{z}_j$),
$u$ admits a factorization $u = p_j \widetilde{z}_j s_j$ with $|s_j| = t_j$. -/
def IsSuffixTuple {α : Type*} (u z : List α) (t : Fin z.length → ℕ) : Prop :=
  ∀ j : Fin z.length, ∃ p s : List α,
    u = p ++ [z.reverse[(j : ℕ)]'(by simp)] ++ s ∧ s.length = t j

/-- Unfolding characterization of `IsSuffixTuple`. -/
lemma isSuffixTuple_def {α : Type*} (u z : List α) (t : Fin z.length → ℕ) :
    IsSuffixTuple u z t ↔ ∀ j : Fin z.length, ∃ p s : List α,
      u = p ++ [z.reverse[(j : ℕ)]'(by simp)] ++ s ∧ s.length = t j :=
  Iff.rfl

/-- Index-wise characterization of `IsSuffixTuple`: $u = p_j \widetilde{z}_j s_j$ with
$|s_j| = t_j$ holds for all $j$ if and only if $t_j < |u|$ and
$u_{|u| - 1 - t_j} = \widetilde{z}_j$ for all $j$. -/
@[simp, grind =]
theorem isSuffixTuple_iff_getElem {α : Type*} (u z : List α) (t : Fin z.length → ℕ) :
    IsSuffixTuple u z t ↔
      ∀ j : Fin z.length, ∃ hj : t j < u.length,
        u[u.length - 1 - t j]'(by omega) = z.reverse[(j : ℕ)]'(by simp) := by
  rw [isSuffixTuple_def]
  refine forall_congr' fun j ↦ ⟨?_, ?_⟩
  · rintro ⟨p, s, hu_eq, hs_len⟩
    have hmid : ∀ (a : α) (w : List α) (hw : w = p ++ [a] ++ s),
        ∃ hj : t j < w.length, w[w.length - 1 - t j]'(by omega) = a := by
      intro a _ hw
      subst hw
      have hlen : (p ++ [a] ++ s).length = p.length + 1 + t j := by
        rw [List.length_append, List.length_append, List.length_singleton, hs_len]
      refine ⟨by omega, ?_⟩
      have h1 : (p ++ [a] ++ s)[p.length]'(by omega) = a := by
        rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
        simp
      have hcongr : (p ++ [a] ++ s)[(p ++ [a] ++ s).length - 1 - t j]'(by omega) =
          (p ++ [a] ++ s)[p.length]'(by omega) := by
        congr 1
        omega
      exact hcongr.trans h1
    exact hmid _ u hu_eq
  · rintro ⟨hj, hget⟩
    let idx := u.length - 1 - t j
    have hidx_lt : idx < u.length := by omega
    refine ⟨u.take idx, u.drop (idx + 1), ?_, ?_⟩
    · rw [← hget]
      simpa [List.append_assoc] using (List.take_append_drop idx u).symm.trans (by
        congr 1
        exact (List.cons_getElem_drop_succ (h := hidx_lt)).symm)
    · simp only [List.length_drop, idx]
      omega

instance instDecidableIsSuffixTuple {α : Type*} [DecidableEq α] (u z : List α)
    (t : Fin z.length → ℕ) : Decidable (IsSuffixTuple u z t) :=
  decidable_of_iff
    (∀ j : Fin z.length, ∃ hj : t j < u.length,
      u[u.length - 1 - t j]'(by omega) = z.reverse[(j : ℕ)]'(by simp))
    (isSuffixTuple_iff_getElem u z t).symm

/-- Every coordinate of an admissible suffix-length tuple is strictly bounded by $|u|$. -/
theorem IsSuffixTuple.lt_length {α : Type*} {u z : List α} {t : Fin z.length → ℕ}
    (ht : IsSuffixTuple u z t) (j : Fin z.length) : t j < u.length :=
  ((isSuffixTuple_iff_getElem u z t).mp ht j).1

/-- Every coordinate of an admissible suffix-length tuple satisfies $t_j \le |u| - 1$. -/
theorem IsSuffixTuple.le_length_sub_one {α : Type*} {u z : List α} {t : Fin z.length → ℕ}
    (ht : IsSuffixTuple u z t) (j : Fin z.length) : t j ≤ u.length - 1 := by
  have hj := ht.lt_length j
  omega

/-- The sum of coordinates of an admissible suffix-length tuple is at most $|z|(|u| - 1)$. -/
theorem IsSuffixTuple.sum_le {α : Type*} {u z : List α} {t : Fin z.length → ℕ}
    (ht : IsSuffixTuple u z t) :
    (∑ j : Fin z.length, t j) ≤ z.length * (u.length - 1) := by
  calc (∑ j : Fin z.length, t j) ≤ ∑ _j : Fin z.length, (u.length - 1) :=
        Finset.sum_le_sum fun j _ ↦ ht.le_length_sub_one j
    _ = z.length * (u.length - 1) := by simp

/-- Characterization of `IsSuffixTuple` in terms of the periodic left-infinite word
$\mathbf{u} = \cdots uuu$. -/
theorem isSuffixTuple_iff_periodicLeftWord {α : Type*} {u : List α} (hu : u ≠ []) (z : List α)
    (t : Fin z.length → ℕ) :
    IsSuffixTuple u z t ↔
      ∀ j : Fin z.length,
        t j < u.length ∧ periodicLeftWord u hu (t j) = z.reverse[(j : ℕ)]'(by simp) := by
  rw [isSuffixTuple_iff_getElem]
  refine forall_congr' fun j ↦ ⟨?_, ?_⟩
  · rintro ⟨hj, hget⟩
    refine ⟨hj, ?_⟩
    rw [periodicLeftWord_def]
    simpa [Nat.mod_eq_of_lt hj] using hget
  · rintro ⟨hj, hper⟩
    refine ⟨hj, ?_⟩
    rw [periodicLeftWord_def] at hper
    simpa [Nat.mod_eq_of_lt hj] using hper

/-- An admissible suffix-length tuple for $(u, z)$ exists if and only if every letter of $z$
appears in $u$. -/
theorem exists_isSuffixTuple_iff_subset {α : Type*} (u z : List α) :
    (∃ t : Fin z.length → ℕ, IsSuffixTuple u z t) ↔ ∀ a ∈ z, a ∈ u := by
  constructor
  · rintro ⟨t, ht⟩ a ha
    have ha_rev : a ∈ z.reverse := List.mem_reverse.mpr ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha_rev
    have hk_z : k < z.length := by simpa using hk
    obtain ⟨hj, hget⟩ := (isSuffixTuple_iff_getElem u z t).mp ht ⟨k, hk_z⟩
    rw [← hget]
    exact List.getElem_mem _
  · intro hsub
    have hex : ∀ j : Fin z.length, ∃ d : ℕ, ∃ hd : d < u.length,
        u[u.length - 1 - d]'(by omega) = z.reverse[(j : ℕ)]'(by simp) := fun j ↦ by
      have hmem : z.reverse[(j : ℕ)]'(by simp) ∈ u :=
        hsub _ (List.mem_reverse.mp (List.getElem_mem _))
      obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem hmem
      refine ⟨u.length - 1 - i, by omega, ?_⟩
      have hidx : u.length - 1 - (u.length - 1 - i) = i := by omega
      simpa [hidx] using hiu
    choose t ht using hex
    exact ⟨t, (isSuffixTuple_iff_getElem u z t).mpr ht⟩

/-- If $(u, z)$ admits no suffix-length tuple (equivalently, some letter of $z$ does not occur in
$u$), then $\binom{u^k}{z}_q = 0$ for all $k \ge 0$. -/
theorem qBinomial_replicate_flatten_eq_zero_of_not_exists_isSuffixTuple {α : Type*}
    [DecidableEq α] {u z : List α} (hnot : ¬ ∃ t : Fin z.length → ℕ, IsSuffixTuple u z t)
    (k : ℕ) :
    qBinomial (List.replicate k u).flatten z = 0 := by
  classical
  rw [exists_isSuffixTuple_iff_subset] at hnot
  push Not at hnot
  obtain ⟨a, haz, hau⟩ := hnot
  rw [qBinomial_eq_sum_subwordEmbedding]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haz
  have hget := e.getElem_val_apply ⟨i, by simpa using hi⟩
  simp only [Subword.ofSubword_toSubword] at hget
  have hmem : z[i] ∈ (List.replicate k u).flatten := by
    rw [← hget]
    exact List.getElem_mem _
  obtain ⟨l, hl, hzl⟩ := List.mem_flatten.mp hmem
  rcases List.eq_of_mem_replicate hl with rfl
  exact absurd hzl hau

end SuffixTuples

/-! ### Exact exponent formula and distinct-copy occurrences -/

section ExponentFormAndDistinctCopies

private lemma sum_fin_val_eq_choose_two (ℓ : ℕ) :
    (∑ j : Fin ℓ, (j : ℕ)) = ℓ.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) ℓ, Finset.sum_range_id, Nat.choose_two_right]

private lemma sum_fin_sub_eq_choose_two' (ℓ : ℕ) :
    (∑ k : Fin ℓ, (ℓ - 1 - (k : ℕ))) = ℓ.choose 2 := by
  let σ : Fin ℓ ≃ Fin ℓ :=
    { toFun := fun k ↦ ⟨ℓ - 1 - (k : ℕ), by have := k.isLt; omega⟩
      invFun := fun k ↦ ⟨ℓ - 1 - (k : ℕ), by have := k.isLt; omega⟩
      left_inv := fun k ↦ Fin.ext (by have := k.isLt; dsimp; omega)
      right_inv := fun k ↦ Fin.ext (by have := k.isLt; dsimp; omega) }
  rw [Fintype.sum_equiv σ (fun k ↦ ℓ - 1 - (k : ℕ)) (fun k ↦ (k : ℕ)) fun _ ↦ rfl,
    sum_fin_val_eq_choose_two]

private lemma orderEmbedding_add_sub_le' {ℓ N : ℕ} (f : Fin ℓ ↪o Fin N) (i j : Fin ℓ)
    (hij : i ≤ j) : (f i : ℕ) + ((j : ℕ) - (i : ℕ)) ≤ (f j : ℕ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing j with
  | zero =>
    have hji : j = i := Fin.ext (by omega)
    subst hji
    simp
  | succ d ih =>
    have hj_lt : (j : ℕ) < ℓ := j.isLt
    have hij_le : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
    let j' : Fin ℓ := ⟨(j : ℕ) - 1, by omega⟩
    have hj' : (j' : ℕ) = (j : ℕ) - 1 := rfl
    have h1 := ih j' (Fin.le_def.mpr (by omega)) (by omega)
    have h2 : (f j' : ℕ) < (f j : ℕ) := f.strictMono (Fin.lt_def.mpr (by omega))
    omega

private lemma embeddingWeight_add_choose_two_general {α : Type*} {w z : List α}
    (e : SubwordEmbedding (toSubword z) (toSubword w)) :
    embeddingWeight e + z.length.choose 2 = ∑ k : Fin z.length, (w.length - 1 - (e k : ℕ)) := by
  rw [embeddingWeight_def, ← sum_fin_sub_eq_choose_two' z.length, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (k : ℕ) < z.length := k.isLt
  let last : Fin (toSubword z).length := ⟨z.length - 1, by simp; omega⟩
  have h1 := orderEmbedding_add_sub_le' e.toOrderEmbedding ⟨(k : ℕ), by simp [hk]⟩ last
    (Fin.le_def.mpr (by dsimp [last]; omega))
  have hlast : (e.toOrderEmbedding last : ℕ) < w.length := (e last).isLt
  have hek : (e.toOrderEmbedding ⟨(k : ℕ), by simp⟩ : ℕ) = (e k : ℕ) := rfl
  rw [hek] at h1
  dsimp [last] at h1
  omega

private lemma periodicLeftWord_mul_add {α : Type*} {u : List α} (hu : u ≠ []) (q t : ℕ) :
    periodicLeftWord u hu (q * u.length + t) = periodicLeftWord u hu t := by
  rw [periodicLeftWord_def, periodicLeftWord_def]
  have hmod : (q * u.length + t) % u.length = t % u.length := by
    rw [mul_comm, Nat.mul_add_mod]
  simp only [hmod]

private lemma getElem_replicate_flatten_periodic {α : Type*} {u : List α} (hu : u ≠ [])
    (K i : ℕ) (hi : i < (List.replicate K u).flatten.length) :
    ((List.replicate K u).flatten)[i]'hi = periodicLeftWord u hu (K * u.length - 1 - i) := by
  have heq : leftPrefix (periodicLeftWord u hu) (K * u.length) = (List.replicate K u).flatten :=
    leftPrefix_periodicLeftWord_mul u hu K
  have hi' : i < (leftPrefix (periodicLeftWord u hu) (K * u.length)).length := by rwa [heq]
  have hget := getElem_leftPrefix (periodicLeftWord u hu) (K * u.length) i hi'
  have hcongr : (leftPrefix (periodicLeftWord u hu) (K * u.length))[i]'hi' =
      ((List.replicate K u).flatten)[i]'hi := by
    generalize hlp : leftPrefix (periodicLeftWord u hu) (K * u.length) = lp at hi' heq
    subst heq
    rfl
  exact hcongr.symm.trans hget

/-- Exact integer exponent decomposition: whenever right-to-left positions
$e_j = (m_j - 1)|u| + t_j$ ($1 \le m_j$) sum to $n + \binom{|z|}{2}$, the exponent $n$ satisfies
$n = \sum_j t_j + (|u|-1)\binom{|z|}{2} + |u|\sum_j (m_j - (j + 1))$. -/
theorem eq_exponent_form {α : Type*} (u z : List α) {t m : Fin z.length → ℕ} {n : ℕ}
    (hm : ∀ j : Fin z.length, 1 ≤ m j)
    (hsum : n + z.length.choose 2 = ∑ j : Fin z.length, ((m j - 1) * u.length + t j)) :
    (n : ℤ) = (∑ j : Fin z.length, (t j : ℤ)) +
      ((u.length : ℤ) - 1) * (z.length.choose 2 : ℤ) +
      (u.length : ℤ) * ∑ j : Fin z.length, ((m j : ℤ) - ((j : ℕ) + 1)) := by
  have hsumZ : ((n + z.length.choose 2 : ℕ) : ℤ) =
      ∑ j : Fin z.length, (((m j - 1) * u.length + t j : ℕ) : ℤ) := by
    exact_mod_cast hsum
  have hterm : ∀ j : Fin z.length,
      (((m j - 1) * u.length + t j : ℕ) : ℤ) =
        (t j : ℤ) + (u.length : ℤ) * (j : ℤ) +
          (u.length : ℤ) * ((m j : ℤ) - ((j : ℕ) + 1)) := fun j ↦ by
    have hmj := hm j
    push_cast [hmj]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum] at hsumZ
  have hchooseZ : (∑ j : Fin z.length, ((j : ℕ) : ℤ)) = (z.length.choose 2 : ℤ) := by
    exact_mod_cast sum_fin_val_eq_choose_two z.length
  rw [hchooseZ] at hsumZ
  push_cast at hsumZ
  linarith

/-- Natural-number form of `eq_exponent_form` when $u$ is non-empty and
$\sum_j (j + 1) \le \sum_j m_j$. -/
theorem eq_exponent_form_nat {α : Type*} {u : List α} (hu : u ≠ []) (z : List α)
    {t m : Fin z.length → ℕ} {n : ℕ} (hm : ∀ j : Fin z.length, 1 ≤ m j)
    (hsum : n + z.length.choose 2 = ∑ j : Fin z.length, ((m j - 1) * u.length + t j))
    (hge : (∑ j : Fin z.length, ((j : ℕ) + 1)) ≤ ∑ j : Fin z.length, m j) :
    n = (∑ j : Fin z.length, t j) + (u.length - 1) * z.length.choose 2 +
      u.length * ((∑ j : Fin z.length, m j) - ∑ j : Fin z.length, ((j : ℕ) + 1)) := by
  have hlen : 1 ≤ u.length := List.length_pos_iff.mpr hu
  have hZ := eq_exponent_form u z hm hsum
  have hdiff : (∑ j : Fin z.length, ((m j : ℤ) - ((j : ℕ) + 1))) =
      (((∑ j : Fin z.length, m j) - ∑ j : Fin z.length, ((j : ℕ) + 1) : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Int.ofNat_sub hge]
    push_cast
    rfl
  rw [hdiff] at hZ
  have hRHS : ((∑ j : Fin z.length, (t j : ℤ)) +
      ((u.length : ℤ) - 1) * (z.length.choose 2 : ℤ) +
      (u.length : ℤ) *
        (((∑ j : Fin z.length, m j) - ∑ j : Fin z.length, ((j : ℕ) + 1) : ℕ) : ℤ)) =
      (((∑ j : Fin z.length, t j) + (u.length - 1) * z.length.choose 2 +
        u.length * ((∑ j : Fin z.length, m j) - ∑ j : Fin z.length, ((j : ℕ) + 1)) : ℕ) : ℤ) := by
    push_cast [hlen]
    ring
  exact Int.ofNat.inj (hZ.trans hRHS)

/-- Subword-embedding specialization of `eq_exponent_form`: every subword embedding $e$ of $z$ in
$u^K$ induces an admissible suffix-length tuple $t$ and $1$-indexed right-to-left copy indices
$m_j \in \{1, \ldots, K\}$ satisfying the exact exponent formula. -/
theorem eq_exponent_form_subwordEmbedding {α : Type*} {u z : List α} (hu : u ≠ []) {K : ℕ}
    (e : SubwordEmbedding (toSubword z) (toSubword (List.replicate K u).flatten)) :
    ∃ t m : Fin z.length → ℕ,
      IsSuffixTuple u z t ∧
      (∀ j : Fin z.length, 1 ≤ m j ∧ m j ≤ K) ∧
      (∀ j : Fin z.length,
        K * u.length - 1 - (e ⟨z.length - 1 - (j : ℕ), by simp; omega⟩ : ℕ) =
          (m j - 1) * u.length + t j) ∧
      (embeddingWeight e : ℤ) = (∑ j : Fin z.length, (t j : ℤ)) +
        ((u.length : ℤ) - 1) * (z.length.choose 2 : ℤ) +
        (u.length : ℤ) * ∑ j : Fin z.length, ((m j : ℤ) - ((j : ℕ) + 1)) := by
  have hlen_pos : 0 < u.length := List.length_pos_iff.mpr hu
  have hw_len : (List.replicate K u).flatten.length = K * u.length := by
    simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  let idxZ (j : Fin z.length) : Fin (toSubword z).length :=
    ⟨z.length - 1 - (j : ℕ), by simp; omega⟩
  let posR (j : Fin z.length) : ℕ := K * u.length - 1 - (e (idxZ j) : ℕ)
  let t (j : Fin z.length) : ℕ := posR j % u.length
  let m (j : Fin z.length) : ℕ := posR j / u.length + 1
  have he_lt : ∀ j : Fin z.length, (e (idxZ j) : ℕ) < K * u.length := fun j ↦ by
    simpa [hw_len] using (e (idxZ j)).isLt
  have hpos_lt : ∀ j : Fin z.length, posR j < K * u.length := fun j ↦ by
    have := he_lt j
    dsimp [posR]
    omega
  have hdecomp : ∀ j : Fin z.length, posR j = (m j - 1) * u.length + t j := fun j ↦ by
    dsimp [m, t]
    have hdiv := Nat.div_add_mod (posR j) u.length
    rw [mul_comm] at hdiv
    exact hdiv.symm
  have hm_bounds : ∀ j : Fin z.length, 1 ≤ m j ∧ m j ≤ K := fun j ↦ by
    refine ⟨Nat.le_add_left 1 _, ?_⟩
    have hq : posR j / u.length < K := (Nat.div_lt_iff_lt_mul hlen_pos).mpr (hpos_lt j)
    dsimp [m]
    omega
  have ht_adm : IsSuffixTuple u z t := by
    rw [isSuffixTuple_iff_periodicLeftWord hu]
    intro j
    refine ⟨Nat.mod_lt _ hlen_pos, ?_⟩
    rw [← periodicLeftWord_mul_add hu (m j - 1) (t j), ← hdecomp j]
    have hget := e.getElem_val_apply (idxZ j)
    simp only [Subword.ofSubword_toSubword] at hget
    have hpref := getElem_replicate_flatten_periodic hu K (e (idxZ j) : ℕ)
      (by simpa [hw_len] using he_lt j)
    exact hpref.symm.trans (hget.trans (by rw [List.getElem_reverse]))
  have hsum : embeddingWeight e + z.length.choose 2 =
      ∑ j : Fin z.length, ((m j - 1) * u.length + t j) := by
    rw [embeddingWeight_add_choose_two_general e, hw_len]
    let σ : Fin z.length ≃ Fin z.length :=
      { toFun := fun k ↦ ⟨z.length - 1 - (k : ℕ), by have := k.isLt; omega⟩
        invFun := fun k ↦ ⟨z.length - 1 - (k : ℕ), by have := k.isLt; omega⟩
        left_inv := fun k ↦ Fin.ext (by have := k.isLt; dsimp; omega)
        right_inv := fun k ↦ Fin.ext (by have := k.isLt; dsimp; omega) }
    refine Fintype.sum_equiv σ
      (fun k : Fin z.length ↦ K * u.length - 1 - (e k : ℕ))
      (fun j : Fin z.length ↦ (m j - 1) * u.length + t j) fun k ↦ ?_
    have hk_eq : idxZ (σ k) = ⟨(k : ℕ), by simp⟩ :=
      Fin.ext (by have := k.isLt; dsimp [idxZ, σ]; omega)
    have hd := hdecomp (σ k)
    dsimp [posR] at hd
    rw [hk_eq] at hd
    exact hd
  exact ⟨t, m, ht_adm, hm_bounds, hdecomp,
    eq_exponent_form u z (fun j ↦ (hm_bounds j).1) hsum⟩

private def subwordEmbeddingOfCopies {α : Type*} {u z : List α} (hu : u ≠ []) {K : ℕ}
    {t r : Fin z.length → ℕ} (ht : IsSuffixTuple u z t) (hr : StrictMono r)
    (hb : ∀ j : Fin z.length, 1 ≤ r j ∧ r j ≤ K) :
    SubwordEmbedding (toSubword z) (toSubword (List.replicate K u).flatten) := by
  have hw_len : (List.replicate K u).flatten.length = K * u.length := by
    simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  let revZ (k : Fin (toSubword z).length) : Fin z.length :=
    ⟨z.length - 1 - (k : ℕ), by have : (k : ℕ) < z.length := k.isLt; omega⟩
  let posR (j : Fin z.length) : ℕ := (r j - 1) * u.length + t j
  have hposR_lt : ∀ j : Fin z.length, posR j < K * u.length := fun j ↦ by
    have hrj := hb j
    have htj := ht.lt_length j
    have hle : r j - 1 + 1 ≤ K := by omega
    calc (r j - 1) * u.length + t j < (r j - 1) * u.length + u.length := by omega
      _ = (r j - 1 + 1) * u.length := by ring
      _ ≤ K * u.length := Nat.mul_le_mul_right u.length hle
  have hposR_mono : StrictMono posR := fun j₁ j₂ hj ↦ by
    have hr12 : r j₁ + 1 ≤ r j₂ := hr hj
    have hr1 : 1 ≤ r j₁ := (hb j₁).1
    have ht1 : t j₁ < u.length := ht.lt_length j₁
    calc (r j₁ - 1) * u.length + t j₁ < (r j₁ - 1) * u.length + u.length := by omega
      _ = r j₁ * u.length := by
          have : r j₁ - 1 + 1 = r j₁ := by omega
          calc (r j₁ - 1) * u.length + u.length = (r j₁ - 1 + 1) * u.length := by ring
            _ = r j₁ * u.length := by rw [this]
      _ ≤ (r j₂ - 1) * u.length := Nat.mul_le_mul_right u.length (by omega)
      _ ≤ (r j₂ - 1) * u.length + t j₂ := Nat.le_add_right _ _
  let f : Fin (toSubword z).length → Fin (toSubword (List.replicate K u).flatten).length :=
    fun k ↦ ⟨K * u.length - 1 - posR (revZ k), by
      have hlt := hposR_lt (revZ k)
      simp only [Subword.length_toSubword, hw_len]
      omega⟩
  have hf_mono : StrictMono f := fun k₁ k₂ hk ↦ Fin.lt_def.mpr (by
    change K * u.length - 1 - posR (revZ k₁) < K * u.length - 1 - posR (revZ k₂)
    have hrev : revZ k₂ < revZ k₁ := Fin.lt_def.mpr (by
      have hk2 : (k₂ : ℕ) < z.length := k₂.isLt
      have hk12 : (k₁ : ℕ) < (k₂ : ℕ) := hk
      dsimp [revZ]
      omega)
    have hlt := hposR_mono hrev
    have hb1 := hposR_lt (revZ k₁)
    omega)
  refine ⟨OrderEmbedding.ofStrictMono f hf_mono, fun k ↦ ?_⟩
  have hk_lt : (k : ℕ) < z.length := k.isLt
  have hfk_lt : (f k : ℕ) < (List.replicate K u).flatten.length := by
    have := (f k).isLt
    simpa using this
  change ((List.replicate K u).flatten)[(f k : ℕ)]'hfk_lt = z[(k : ℕ)]'hk_lt
  rw [getElem_replicate_flatten_periodic hu K (f k : ℕ) hfk_lt]
  have hsub : K * u.length - 1 - (f k : ℕ) = posR (revZ k) := by
    have hb1 := hposR_lt (revZ k)
    change K * u.length - 1 - (K * u.length - 1 - posR (revZ k)) = posR (revZ k)
    omega
  rw [hsub]
  dsimp [posR]
  rw [periodicLeftWord_mul_add hu,
    ((isSuffixTuple_iff_periodicLeftWord hu z t).mp ht (revZ k)).2, List.getElem_reverse]
  congr 1
  dsimp [revZ]
  omega

private lemma subwordEmbeddingOfCopies_val {α : Type*} {u z : List α} (hu : u ≠ []) {K : ℕ}
    {t r : Fin z.length → ℕ} (ht : IsSuffixTuple u z t) (hr : StrictMono r)
    (hb : ∀ j : Fin z.length, 1 ≤ r j ∧ r j ≤ K) (k : Fin (toSubword z).length) :
    (subwordEmbeddingOfCopies hu ht hr hb k : ℕ) =
      K * u.length - 1 -
        ((r ⟨z.length - 1 - (k : ℕ), by have : (k : ℕ) < z.length := k.isLt; omega⟩ - 1) *
          u.length +
          t ⟨z.length - 1 - (k : ℕ), by have : (k : ℕ) < z.length := k.isLt; omega⟩) :=
  rfl

/-- For every non-empty words $u, z$ and every
$n \ge |z|(|u|-1) + (|u|-1)\binom{|z|}{2}$, if $[q^n]\binom{u^{n+|z|}}{z}_q \ne 0$, then there
exists an occurrence of $z$ in $u^{n+|z|}$ of weight $n$ whose letters appear in pairwise distinct
copies of $u$. -/
theorem claim_distinct_copies {α : Type*} [DecidableEq α] {u z : List α}
    (hu : u ≠ []) (hz : z ≠ []) {n : ℕ}
    (hn : z.length * (u.length - 1) + (u.length - 1) * z.length.choose 2 ≤ n)
    (hcoeff : (qBinomial ((List.replicate (n + z.length) u).flatten) z).coeff n ≠ 0) :
    ∃ (t r : Fin z.length → ℕ)
      (e : SubwordEmbedding (toSubword z)
        (toSubword (List.replicate (n + z.length) u).flatten)),
      IsSuffixTuple u z t ∧
      StrictMono r ∧
      (∀ j : Fin z.length, 1 ≤ r j ∧ r j ≤ n + z.length) ∧
      embeddingWeight e = n ∧
      (∀ j : Fin z.length,
        (n + z.length) * u.length - 1 -
            (e ⟨z.length - 1 - (j : ℕ), by simp; omega⟩ : ℕ) =
          (r j - 1) * u.length + t j) ∧
      Function.Injective (fun k : Fin (toSubword z).length ↦ (e k : ℕ) / u.length) := by
  classical
  have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu
  have hz_pos : 1 ≤ z.length := List.length_pos_iff.mpr hz
  have hex_e₀ : ∃ e₀ : SubwordEmbedding (toSubword z)
      (toSubword (List.replicate (n + z.length) u).flatten), embeddingWeight e₀ = n := by
    by_contra! hall
    apply hcoeff
    rw [qBinomial_eq_sum_subwordEmbedding, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun e₀ _ ↦ ?_
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · exact absurd h.symm (hall e₀)
    · rfl
  obtain ⟨e₀, he₀⟩ := hex_e₀
  obtain ⟨t, m₀, ht, hm₀, _, hexp⟩ := eq_exponent_form_subwordEmbedding hu e₀
  rw [he₀] at hexp
  set S_int : ℤ := ∑ j : Fin z.length, ((m₀ j : ℤ) - ((j : ℕ) + 1))
  have ht_sum : (∑ j : Fin z.length, (t j : ℤ)) ≤ (z.length : ℤ) * ((u.length : ℤ) - 1) := by
    have hnat := ht.sum_le
    have hcast : ((∑ j : Fin z.length, t j : ℕ) : ℤ) ≤
        ((z.length * (u.length - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
    simpa [hu_pos] using hcast
  have hn_int : (z.length : ℤ) * ((u.length : ℤ) - 1) +
      ((u.length : ℤ) - 1) * (z.length.choose 2 : ℤ) ≤ (n : ℤ) := by
    have hcast : ((z.length * (u.length - 1) + (u.length - 1) * z.length.choose 2 : ℕ) : ℤ) ≤
        (n : ℤ) := by exact_mod_cast hn
    simpa [hu_pos] using hcast
  have hmul_nonneg : 0 ≤ (u.length : ℤ) * S_int := by linarith
  have hS_nonneg : 0 ≤ S_int :=
    nonneg_of_mul_nonneg_right hmul_nonneg (by positivity)
  have ht_nonneg : 0 ≤ ∑ j : Fin z.length, (t j : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hchoose_nonneg : 0 ≤ ((u.length : ℤ) - 1) * (z.length.choose 2 : ℤ) :=
    mul_nonneg (by omega) (Nat.cast_nonneg _)
  have hS_le_mul : S_int ≤ (u.length : ℤ) * S_int := by
    nlinarith
  have hS_le_n : S_int ≤ (n : ℤ) := by linarith
  set S : ℕ := S_int.toNat
  have hS_eq : (S : ℤ) = S_int := Int.toNat_of_nonneg hS_nonneg
  have hS_nat_le : S ≤ n := by
    have : (S : ℤ) ≤ (n : ℤ) := by linarith
    exact_mod_cast this
  let r : Fin z.length → ℕ := fun j ↦
    if (j : ℕ) + 1 < z.length then (j : ℕ) + 1 else z.length + S
  have hr_mono : StrictMono r := fun j₁ j₂ hj ↦ by
    have hj₂ : (j₂ : ℕ) < z.length := j₂.isLt
    have hj₁₂ : (j₁ : ℕ) < (j₂ : ℕ) := hj
    dsimp [r]
    split_ifs <;> omega
  have hr_bounds : ∀ j : Fin z.length, 1 ≤ r j ∧ r j ≤ n + z.length := fun j ↦ by
    dsimp [r]
    split_ifs <;> exact ⟨by omega, by omega⟩
  let e := subwordEmbeddingOfCopies hu ht hr_mono hr_bounds
  have hw_len : (List.replicate (n + z.length) u).flatten.length =
      (n + z.length) * u.length := by
    simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  have he_pos : ∀ j : Fin z.length,
      (n + z.length) * u.length - 1 - (e ⟨z.length - 1 - (j : ℕ), by simp; omega⟩ : ℕ) =
        (r j - 1) * u.length + t j := fun j ↦ by
    have hrj := hr_bounds j
    have htj := ht.lt_length j
    have hlt : (r j - 1) * u.length + t j < (n + z.length) * u.length := by
      calc (r j - 1) * u.length + t j < (r j - 1) * u.length + u.length := by omega
        _ = (r j - 1 + 1) * u.length := by ring
        _ ≤ (n + z.length) * u.length := Nat.mul_le_mul_right u.length (by omega)
    have hval := subwordEmbeddingOfCopies_val hu ht hr_mono hr_bounds
      ⟨z.length - 1 - (j : ℕ), by simp; omega⟩
    have hj_eq : (⟨z.length - 1 - (z.length - 1 - (j : ℕ)),
        by have := j.isLt; omega⟩ : Fin z.length) = j :=
      Fin.ext (by have := j.isLt; dsimp; omega)
    change (n + z.length) * u.length - 1 -
      (subwordEmbeddingOfCopies hu ht hr_mono hr_bounds
        ⟨z.length - 1 - (j : ℕ), by simp; omega⟩ : ℕ) = _
    rw [hval, hj_eq]
    omega
  have hr_diff_sum : (∑ j : Fin z.length, ((r j : ℤ) - ((j : ℕ) + 1))) = S_int := by
    let jLast : Fin z.length := ⟨z.length - 1, by omega⟩
    have hterm : ∀ j : Fin z.length,
        (r j : ℤ) - ((j : ℕ) + 1) = if j = jLast then (S : ℤ) else 0 := fun j ↦ by
      have hj_lt : (j : ℕ) < z.length := j.isLt
      dsimp [r]
      split_ifs with h1 h2 h2
      · exfalso
        have : (j : ℕ) = z.length - 1 := congrArg Fin.val h2
        omega
      · push_cast
        ring
      · have hj_eq : (j : ℕ) + 1 = z.length := by omega
        push_cast
        linarith
      · exfalso
        apply h2
        exact Fin.ext (by dsimp [jLast]; omega)
    simp_rw [hterm]
    simp [hS_eq]
  have he_weight : embeddingWeight e = n := by
    have hsum_e : embeddingWeight e + z.length.choose 2 =
        ∑ j : Fin z.length, ((r j - 1) * u.length + t j) := by
      rw [embeddingWeight_add_choose_two_general e, hw_len]
      let σ : Fin z.length ≃ Fin z.length :=
        { toFun := fun k ↦ ⟨z.length - 1 - (k : ℕ), by have := k.isLt; omega⟩
          invFun := fun k ↦ ⟨z.length - 1 - (k : ℕ), by have := k.isLt; omega⟩
          left_inv := fun k ↦ Fin.ext (by have := k.isLt; dsimp; omega)
          right_inv := fun k ↦ Fin.ext (by have := k.isLt; dsimp; omega) }
      refine Fintype.sum_equiv σ
        (fun k : Fin z.length ↦ (n + z.length) * u.length - 1 - (e k : ℕ))
        (fun j : Fin z.length ↦ (r j - 1) * u.length + t j) fun k ↦ ?_
      have hp := he_pos (σ k)
      have hk_id : (⟨z.length - 1 - (σ k : ℕ), by simp; omega⟩ : Fin (toSubword z).length) =
          ⟨(k : ℕ), by simp⟩ :=
        Fin.ext (by have := k.isLt; dsimp [σ]; omega)
      rw [hk_id] at hp
      exact hp
    have hexp_e := eq_exponent_form u z (fun j ↦ (hr_bounds j).1) hsum_e
    rw [hr_diff_sum] at hexp_e
    exact Int.ofNat.inj (hexp_e.trans hexp.symm)
  have hinj : Function.Injective (fun k : Fin (toSubword z).length ↦ (e k : ℕ) / u.length) := by
    have hquot : ∀ k : Fin (toSubword z).length,
        (e k : ℕ) / u.length =
          n + z.length - r ⟨z.length - 1 - (k : ℕ), by have := k.isLt; omega⟩ := fun k ↦ by
      let j : Fin z.length := ⟨z.length - 1 - (k : ℕ), by have := k.isLt; omega⟩
      have hk_eq : (e k : ℕ) = (n + z.length) * u.length - 1 - ((r j - 1) * u.length + t j) :=
        subwordEmbeddingOfCopies_val hu ht hr_mono hr_bounds k
      have hrj := hr_bounds j
      have htj := ht.lt_length j
      have hlt_rhs : (r j - 1) * u.length + t j < (n + z.length) * u.length := by
        calc (r j - 1) * u.length + t j < (r j - 1) * u.length + u.length := by omega
          _ = (r j - 1 + 1) * u.length := by ring
          _ ≤ (n + z.length) * u.length := Nat.mul_le_mul_right u.length (by omega)
      have hdecomp : (n + z.length) * u.length - 1 - ((r j - 1) * u.length + t j) =
          (u.length - 1 - t j) + (n + z.length - r j) * u.length := by
        have hZ : (((n + z.length) * u.length - 1 - ((r j - 1) * u.length + t j) : ℕ) : ℤ) =
            (((u.length - 1 - t j) + (n + z.length - r j) * u.length : ℕ) : ℤ) := by
          have h1 : 1 ≤ (n + z.length) * u.length := by omega
          have h2 : (r j - 1) * u.length + t j ≤ (n + z.length) * u.length - 1 := by omega
          have h3 : t j ≤ u.length - 1 := by omega
          have h4 : 1 ≤ r j := hrj.1
          have h5 : r j ≤ n + z.length := hrj.2
          push_cast [h1, h2, h3, hu_pos, h4, h5]
          ring
        exact_mod_cast hZ
      rw [hk_eq, hdecomp, Nat.add_mul_div_right _ _ hu_pos,
        Nat.div_eq_of_lt (by omega), zero_add]
    intro k₁ k₂ hq
    dsimp only at hq
    rw [hquot k₁, hquot k₂] at hq
    let j₁ : Fin z.length := ⟨z.length - 1 - (k₁ : ℕ), by have := k₁.isLt; omega⟩
    let j₂ : Fin z.length := ⟨z.length - 1 - (k₂ : ℕ), by have := k₂.isLt; omega⟩
    change n + z.length - r j₁ = n + z.length - r j₂ at hq
    have hr1 := (hr_bounds j₁).2
    have hr2 := (hr_bounds j₂).2
    have hr_eq : r j₁ = r j₂ := by omega
    have hj_eq : j₁ = j₂ := hr_mono.injective hr_eq
    have hval_eq : z.length - 1 - (k₁ : ℕ) = z.length - 1 - (k₂ : ℕ) := congrArg Fin.val hj_eq
    have hk1 : (k₁ : ℕ) < z.length := k₁.isLt
    have hk2 : (k₂ : ℕ) < z.length := k₂.isLt
    exact Fin.ext (by omega)
  exact ⟨t, r, e, ht, hr_mono, hr_bounds, he_weight, he_pos, hinj⟩

end ExponentFormAndDistinctCopies

/-! ### Congruence characterization and periodic growth dichotomy -/

section CongruenceAndGrowthDichotomy

/-- A natural number $r$ is an admissible residue for $(u, z)$ if there exists an admissible
suffix-length tuple $t$ satisfying $r \equiv \sum_j t_j - \binom{|z|}{2} \pmod{|u|}$. -/
def HasAdmissibleResidue {α : Type*} (u z : List α) (r : ℕ) : Prop :=
  ∃ t : Fin z.length → ℕ, IsSuffixTuple u z t ∧
    (r : ℤ) ≡ (∑ j : Fin z.length, (t j : ℤ)) - (z.length.choose 2 : ℤ) [ZMOD (u.length : ℤ)]

/-- Unfolding characterization of `HasAdmissibleResidue`. -/
lemma hasAdmissibleResidue_def {α : Type*} (u z : List α) (r : ℕ) :
    HasAdmissibleResidue u z r ↔
      ∃ t : Fin z.length → ℕ, IsSuffixTuple u z t ∧
        (r : ℤ) ≡ (∑ j : Fin z.length, (t j : ℤ)) - (z.length.choose 2 : ℤ)
          [ZMOD (u.length : ℤ)] :=
  Iff.rfl

/-- Finite-domain characterization of `HasAdmissibleResidue` over tuples in
`Fin z.length → Fin u.length`. -/
theorem hasAdmissibleResidue_iff_exists_fin {α : Type*} (u z : List α) (r : ℕ) :
    HasAdmissibleResidue u z r ↔
      ∃ f : Fin z.length → Fin u.length,
        IsSuffixTuple u z (fun j ↦ (f j : ℕ)) ∧
        (r : ℤ) ≡ (∑ j : Fin z.length, ((f j : ℕ) : ℤ)) - (z.length.choose 2 : ℤ)
          [ZMOD (u.length : ℤ)] := by
  rw [hasAdmissibleResidue_def]
  constructor
  · rintro ⟨t, ht, hmod⟩
    exact ⟨fun j ↦ ⟨t j, ht.lt_length j⟩, ht, hmod⟩
  · rintro ⟨f, hf, hmod⟩
    exact ⟨fun j ↦ (f j : ℕ), hf, hmod⟩

instance instDecidableHasAdmissibleResidue {α : Type*} [DecidableEq α] (u z : List α) (r : ℕ) :
    Decidable (HasAdmissibleResidue u z r) :=
  decidable_of_iff _ (hasAdmissibleResidue_iff_exists_fin u z r).symm

/-- Periodicity of `HasAdmissibleResidue` under shifts by multiples of $|u|$. -/
@[simp, grind =]
theorem hasAdmissibleResidue_add_mul_length {α : Type*} (u z : List α) (r i : ℕ) :
    HasAdmissibleResidue u z (r + i * u.length) ↔ HasAdmissibleResidue u z r := by
  rw [hasAdmissibleResidue_def, hasAdmissibleResidue_def]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have hshift : ((r + i * u.length : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (u.length : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(i : ℤ), ?_⟩
    push_cast
    ring
  exact ⟨fun h ↦ hshift.symm.trans h, fun h ↦ hshift.trans h⟩

/-- `HasAdmissibleResidue` depends only on $n \bmod |u|$. -/
@[simp, grind =]
theorem hasAdmissibleResidue_mod {α : Type*} (u z : List α) (n : ℕ) :
    HasAdmissibleResidue u z (n % u.length) ↔ HasAdmissibleResidue u z n := by
  conv_rhs => rw [← Nat.mod_add_div n u.length]
  rw [mul_comm (u.length) (n / u.length), hasAdmissibleResidue_add_mul_length]

/-- Exact vanishing: if $n$ does not satisfy the modulo-$|u|$ congruence condition
`HasAdmissibleResidue u z n`, then $[q^n]\mathfrak{s}_{\mathbf{u}, z} = 0$. -/
theorem coeff_qBinSeries_periodic_eq_zero_of_not_hasAdmissibleResidue {α : Type*} [DecidableEq α]
    {u z : List α} (hu : u ≠ []) {n : ℕ} (hnot : ¬ HasAdmissibleResidue u z n) :
    (qBinSeries (periodicLeftWord u hu) z).coeff n = 0 := by
  classical
  by_contra hne
  apply hnot
  change PowerSeries.coeff n (qBinSeries (periodicLeftWord u hu) z) ≠ 0 at hne
  rw [coeff_qBinSeries_eq_orderedSumCount, Computability.orderedSumCount_def] at hne
  obtain ⟨⟨e, hmatch, hsum⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
  have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
  let iso : Fin z.length ≃o Fin z.reverse.length := Fin.castOrderIso (by simp)
  let pos (j : Fin z.length) : ℕ := (e (iso j) : ℕ)
  let t (j : Fin z.length) : ℕ := pos j % u.length
  let m (j : Fin z.length) : ℕ := pos j / u.length + 1
  have hdecomp : ∀ j : Fin z.length, pos j = (m j - 1) * u.length + t j := fun j ↦ by
    dsimp [m, t]
    have hdiv := Nat.div_add_mod (pos j) u.length
    rw [mul_comm] at hdiv
    exact hdiv.symm
  have ht_adm : IsSuffixTuple u z t := by
    rw [isSuffixTuple_iff_periodicLeftWord hu]
    intro j
    refine ⟨Nat.mod_lt _ hu_pos, ?_⟩
    rw [← periodicLeftWord_mul_add hu (m j - 1) (t j), ← hdecomp j]
    simpa [pos, iso] using hmatch (iso j)
  have hsum_pos : n + z.length.choose 2 =
      ∑ j : Fin z.length, ((m j - 1) * u.length + t j) := by
    have h1 : (∑ j : Fin z.length, pos j) = n + z.length.choose 2 :=
      (Fintype.sum_equiv iso.toEquiv (fun j ↦ pos j) (fun r ↦ (e r : ℕ)) fun _ ↦ rfl).trans hsum
    simpa [hdecomp] using h1.symm
  have hexp := eq_exponent_form u z (fun _ ↦ Nat.le_add_left 1 _) hsum_pos
  refine ⟨t, ht_adm, ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨-((z.length.choose 2 : ℤ) + ∑ j : Fin z.length, ((m j : ℤ) - ((j : ℕ) + 1))), ?_⟩
  linarith

private def orderedOccurrenceFromQuotients {α : Type*} {u z : List α} (hu : u ≠ [])
    {t q : Fin z.length → ℕ} {M : ℕ} (ht : IsSuffixTuple u z t) (hq : StrictMono q)
    (hsum : (∑ j : Fin z.length, (q j * u.length + t j)) = M) :
    { e : Fin z.reverse.length ↪o Fin (M + 1) //
      (∀ j, periodicLeftWord u hu (e j) = z.reverse[j]) ∧ (∑ j, (e j : ℕ)) = M } := by
  let iso : Fin z.reverse.length ≃o Fin z.length := Fin.castOrderIso (by simp)
  let pos (r : Fin z.reverse.length) : ℕ := q (iso r) * u.length + t (iso r)
  have hsum_r : (∑ r : Fin z.reverse.length, pos r) = M :=
    (Fintype.sum_equiv iso.toEquiv pos (fun j ↦ q j * u.length + t j) fun _ ↦ rfl).trans hsum
  let f (r : Fin z.reverse.length) : Fin (M + 1) :=
    ⟨pos r, by
      have hle : pos r ≤ M := by
        rw [← hsum_r]
        exact Finset.single_le_sum (f := pos) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      omega⟩
  have hf_mono : StrictMono f := fun r₁ r₂ hr ↦ Fin.lt_def.mpr (by
    change pos r₁ < pos r₂
    have hq12 : q (iso r₁) + 1 ≤ q (iso r₂) := hq (iso.strictMono hr)
    have ht1 : t (iso r₁) < u.length := ht.lt_length (iso r₁)
    dsimp [pos]
    calc q (iso r₁) * u.length + t (iso r₁) < q (iso r₁) * u.length + u.length := by omega
      _ = (q (iso r₁) + 1) * u.length := by ring
      _ ≤ q (iso r₂) * u.length := Nat.mul_le_mul_right u.length hq12
      _ ≤ q (iso r₂) * u.length + t (iso r₂) := Nat.le_add_right _ _)
  refine ⟨OrderEmbedding.ofStrictMono f hf_mono, fun r ↦ ?_, hsum_r⟩
  change periodicLeftWord u hu (q (iso r) * u.length + t (iso r)) = z.reverse[r]
  rw [periodicLeftWord_mul_add hu,
    ((isSuffixTuple_iff_periodicLeftWord hu z t).mp ht (iso r)).2]
  rfl

/-- Eventual non-vanishing characterization: for non-empty words $u, z$ and every
$n \ge |z|(|u|-1) + (|u|-1)\binom{|z|}{2}$, $[q^n]\mathfrak{s}_{\mathbf{u}, z} \ne 0$ if and only
if `HasAdmissibleResidue u z n` holds. -/
theorem eventually_coeff_qBinSeries_periodic_ne_zero_iff {α : Type*} [DecidableEq α]
    {u z : List α} (hu : u ≠ []) (hz : z ≠ []) {n : ℕ}
    (hn : z.length * (u.length - 1) + (u.length - 1) * z.length.choose 2 ≤ n) :
    (qBinSeries (periodicLeftWord u hu) z).coeff n ≠ 0 ↔ HasAdmissibleResidue u z n := by
  classical
  refine ⟨fun hne ↦ by
    by_contra hnot
    exact hne (coeff_qBinSeries_periodic_eq_zero_of_not_hasAdmissibleResidue hu hnot), ?_⟩
  rintro ⟨t, ht, hmod⟩
  have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu
  have hz_pos : 1 ≤ z.length := List.length_pos_iff.mpr hz
  set D : ℤ := (n : ℤ) - (∑ j : Fin z.length, (t j : ℤ)) -
    ((u.length : ℤ) - 1) * (z.length.choose 2 : ℤ)
  have ht_sum : (∑ j : Fin z.length, (t j : ℤ)) ≤ (z.length : ℤ) * ((u.length : ℤ) - 1) := by
    have hcast : ((∑ j : Fin z.length, t j : ℕ) : ℤ) ≤
        ((z.length * (u.length - 1) : ℕ) : ℤ) := by exact_mod_cast ht.sum_le
    simpa [hu_pos] using hcast
  have hn_int : (z.length : ℤ) * ((u.length : ℤ) - 1) +
      ((u.length : ℤ) - 1) * (z.length.choose 2 : ℤ) ≤ (n : ℤ) := by
    have hcast : ((z.length * (u.length - 1) + (u.length - 1) * z.length.choose 2 : ℕ) : ℤ) ≤
        (n : ℤ) := by exact_mod_cast hn
    simpa [hu_pos] using hcast
  have hD_nonneg : 0 ≤ D := by linarith
  have hD_dvd : (u.length : ℤ) ∣ D := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
    refine ⟨k - (z.length.choose 2 : ℤ), ?_⟩
    dsimp [D]
    linarith
  obtain ⟨S_int, hD_eq⟩ := hD_dvd
  have hS_nonneg : 0 ≤ S_int :=
    nonneg_of_mul_nonneg_right (hD_eq ▸ hD_nonneg) (by positivity)
  set S : ℕ := S_int.toNat
  have hS_eq : (S : ℤ) = S_int := Int.toNat_of_nonneg hS_nonneg
  let q : Fin z.length → ℕ := fun j ↦
    if (j : ℕ) + 1 < z.length then (j : ℕ) else (j : ℕ) + S
  have hq_mono : StrictMono q := fun j₁ j₂ hj ↦ by
    have hj₂ : (j₂ : ℕ) < z.length := j₂.isLt
    have hj₁₂ : (j₁ : ℕ) < (j₂ : ℕ) := hj
    dsimp [q]
    split_ifs <;> omega
  have hq_sum : (∑ j : Fin z.length, q j) = z.length.choose 2 + S := by
    let jLast : Fin z.length := ⟨z.length - 1, by omega⟩
    have hterm : ∀ j : Fin z.length,
        q j = (j : ℕ) + if j = jLast then S else 0 := fun j ↦ by
      have hj_lt : (j : ℕ) < z.length := j.isLt
      dsimp [q]
      split_ifs with h1 h2 h2
      · exfalso
        have : (j : ℕ) = z.length - 1 := congrArg Fin.val h2
        omega
      · omega
      · omega
      · exfalso
        apply h2
        exact Fin.ext (by dsimp [jLast]; omega)
    simp_rw [hterm, Finset.sum_add_distrib, sum_fin_val_eq_choose_two]
    simp
  have hsum_pos : (∑ j : Fin z.length, (q j * u.length + t j)) = n + z.length.choose 2 := by
    have h1 : (∑ j : Fin z.length, (q j * u.length + t j)) =
        (∑ j : Fin z.length, q j) * u.length + ∑ j : Fin z.length, t j := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [h1, hq_sum]
    have hZ : (((z.length.choose 2 + S) * u.length + ∑ j : Fin z.length, t j : ℕ) : ℤ) =
        ((n + z.length.choose 2 : ℕ) : ℤ) := by
      push_cast
      dsimp [D] at hD_eq
      rw [← hS_eq] at hD_eq
      linarith
    exact_mod_cast hZ
  change PowerSeries.coeff n (qBinSeries (periodicLeftWord u hu) z) ≠ 0
  rw [coeff_qBinSeries_eq_orderedSumCount, Computability.orderedSumCount_def]
  exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr
    ⟨orderedOccurrenceFromQuotients hu ht hq_mono hsum_pos⟩)

/-- Filter formulation of `eventually_coeff_qBinSeries_periodic_ne_zero_iff`. -/
theorem eventually_atTop_coeff_qBinSeries_periodic_ne_zero_iff {α : Type*} [DecidableEq α]
    {u z : List α} (hu : u ≠ []) (hz : z ≠ []) :
    ∀ᶠ n in Filter.atTop,
      (qBinSeries (periodicLeftWord u hu) z).coeff n ≠ 0 ↔ HasAdmissibleResidue u z n := by
  filter_upwards [Filter.eventually_ge_atTop
    (z.length * (u.length - 1) + (u.length - 1) * z.length.choose 2)] with n hn
  exact eventually_coeff_qBinSeries_periodic_ne_zero_iff hu hz hn

private lemma card_le_orderedSumCount_periodic_of_sum_eq {α : Type*} [DecidableEq α]
    {u z : List α} (hu : u ≠ []) (hz : z ≠ []) {t : Fin z.length → ℕ}
    (ht : IsSuffixTuple u z t) {m n : ℕ}
    (hn : n + z.length.choose 2 =
      (z.length.choose 2 + m) * u.length + ∑ j : Fin z.length, t j) :
    (m / z.length ^ 2 + 1) ^ (z.length - 1) ≤
      (qBinSeries (periodicLeftWord u hu) z).coeff n := by
  classical
  have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
  have hz_pos : 1 ≤ z.length := List.length_pos_iff.mpr hz
  set d := z.length - 1
  set B := m / z.length ^ 2
  have hd_len : d + 1 = z.length := by omega
  let isoZ : Fin z.length ≃o Fin (d + 1) := Fin.castOrderIso hd_len.symm
  let pSum (x : Fin d → Fin (B + 1)) (s : Fin d) : ℕ :=
    ∑ a ∈ Finset.univ.filter (· ≤ s), (x a : ℕ)
  have hpSum_le : ∀ (x : Fin d → Fin (B + 1)) (s : Fin d), pSum x s ≤ d * B := fun x s ↦ by
    calc pSum x s ≤ ∑ _a : Fin d, (x _a : ℕ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Nat.zero_le _
      _ ≤ ∑ _a : Fin d, B := Finset.sum_le_sum fun a _ ↦ Nat.le_of_lt_succ (x a).isLt
      _ = d * B := by simp
  have htot_le : ∀ (x : Fin d → Fin (B + 1)),
      (∑ s : Fin d, pSum x s) + d * B ≤ m := fun x ↦ by
    have h1 : (∑ s : Fin d, pSum x s) ≤ d * (d * B) := by
      calc (∑ s : Fin d, pSum x s) ≤ ∑ _s : Fin d, (d * B) :=
            Finset.sum_le_sum fun s _ ↦ hpSum_le x s
        _ = d * (d * B) := by simp
    have h2 : d * (d * B) + d * B ≤ z.length ^ 2 * B := by
      rw [← hd_len]
      have hd_sq : d * d + d ≤ (d + 1) ^ 2 := by nlinarith
      calc d * (d * B) + d * B = (d * d + d) * B := by ring
        _ ≤ (d + 1) ^ 2 * B := Nat.mul_le_mul_right B hd_sq
    exact (Nat.add_le_add_right h1 (d * B)).trans (h2.trans (Nat.mul_div_le m (z.length ^ 2)))
  let kTuple (x : Fin d → Fin (B + 1)) : Fin (d + 1) → ℕ :=
    Fin.lastCases (m - ∑ s : Fin d, pSum x s) (pSum x)
  have hk_mono : ∀ x : Fin d → Fin (B + 1), Monotone (kTuple x) := by
    intro x i₁ i₂
    refine Fin.lastCases ?_ (fun s₁ ↦ ?_) i₁ <;>
      refine Fin.lastCases ?_ (fun s₂ ↦ ?_) i₂ <;> intro hi
    · exact le_rfl
    · exact absurd hi (not_le_of_gt (Fin.castSucc_lt_last s₂))
    · have h1 := hpSum_le x s₁
      have h2 := htot_le x
      simp only [kTuple, Fin.lastCases_castSucc, Fin.lastCases_last]
      omega
    · simp only [kTuple, Fin.lastCases_castSucc]
      have hs12 : s₁ ≤ s₂ := Fin.castSucc_le_castSucc_iff.mp hi
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a,
          le_trans (Finset.mem_filter.mp ha).2 hs12⟩)
        fun _ _ _ ↦ Nat.zero_le _
  have hk_sum : ∀ x : Fin d → Fin (B + 1), (∑ i : Fin (d + 1), kTuple x i) = m := fun x ↦ by
    rw [Fin.sum_univ_castSucc]
    simp only [kTuple, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hle : (∑ s : Fin d, pSum x s) ≤ m := le_trans (Nat.le_add_right _ _) (htot_le x)
    omega
  let qTuple (x : Fin d → Fin (B + 1)) (j : Fin z.length) : ℕ :=
    kTuple x (isoZ j) + (j : ℕ)
  have hq_mono : ∀ x : Fin d → Fin (B + 1), StrictMono (qTuple x) := fun x j₁ j₂ hj ↦ by
    have hk_le : kTuple x (isoZ j₁) ≤ kTuple x (isoZ j₂) :=
      hk_mono x (isoZ.monotone (le_of_lt hj))
    have hj_lt : (j₁ : ℕ) < (j₂ : ℕ) := hj
    dsimp [qTuple]
    omega
  have hq_sum : ∀ x : Fin d → Fin (B + 1),
      (∑ j : Fin z.length, (qTuple x j * u.length + t j)) = n + z.length.choose 2 := fun x ↦ by
    have hksum : (∑ j : Fin z.length, kTuple x (isoZ j)) = m :=
      (Fintype.sum_equiv isoZ.toEquiv (fun j ↦ kTuple x (isoZ j)) (kTuple x)
        fun _ ↦ rfl).trans (hk_sum x)
    calc (∑ j : Fin z.length, (qTuple x j * u.length + t j))
        = (∑ j : Fin z.length, qTuple x j) * u.length + ∑ j : Fin z.length, t j := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = ((∑ j : Fin z.length, kTuple x (isoZ j)) + ∑ j : Fin z.length, (j : ℕ)) * u.length +
            ∑ j : Fin z.length, t j := by
          simp only [qTuple, Finset.sum_add_distrib]
      _ = (z.length.choose 2 + m) * u.length + ∑ j : Fin z.length, t j := by
          rw [hksum, sum_fin_val_eq_choose_two]
          ring
      _ = n + z.length.choose 2 := hn.symm
  change (B + 1) ^ d ≤ PowerSeries.coeff n (qBinSeries (periodicLeftWord u hu) z)
  rw [coeff_qBinSeries_eq_orderedSumCount, Computability.orderedSumCount_def]
  let ψ : (Fin d → Fin (B + 1)) →
      { e : Fin z.reverse.length ↪o Fin (n + z.length.choose 2 + 1) //
        (∀ j, periodicLeftWord u hu (e j) = z.reverse[j]) ∧
          (∑ j, (e j : ℕ)) = n + z.length.choose 2 } :=
    fun x ↦ orderedOccurrenceFromQuotients hu ht (hq_mono x) (hq_sum x)
  have hψ : Function.Injective ψ := by
    intro x₁ x₂ h
    have hpSum_eq : ∀ s : Fin d, pSum x₁ s = pSum x₂ s := fun s ↦ by
      let r : Fin z.reverse.length := ⟨(s : ℕ), by
        have := s.isLt
        simp only [List.length_reverse]
        omega⟩
      have he_eq : ((ψ x₁).1 r : ℕ) = ((ψ x₂).1 r : ℕ) :=
        congrArg (fun w ↦ (w.1 r : ℕ)) h
      have hval : ∀ x : Fin d → Fin (B + 1),
          ((ψ x).1 r : ℕ) / u.length = pSum x s + (s : ℕ) := fun x ↦ by
        let j : Fin z.length := ⟨(s : ℕ), by have := s.isLt; omega⟩
        have hpos : ((ψ x).1 r : ℕ) = qTuple x j * u.length + t j := rfl
        have htj : t j < u.length := ht.lt_length j
        rw [hpos, mul_comm, Nat.mul_add_div hu_pos, Nat.div_eq_of_lt htj, add_zero]
        have hiso : isoZ j = s.castSucc := Fin.ext rfl
        simp [qTuple, kTuple, hiso, j]
      have hdiv_eq : ((ψ x₁).1 r : ℕ) / u.length = ((ψ x₂).1 r : ℕ) / u.length :=
        congrArg (· / u.length) he_eq
      rw [hval x₁, hval x₂] at hdiv_eq
      omega
    have hrec : ∀ n_idx : ℕ, ∀ hn_lt : n_idx < d,
        x₁ ⟨n_idx, hn_lt⟩ = x₂ ⟨n_idx, hn_lt⟩ := by
      intro n_idx
      induction n_idx using Nat.strong_induction_on with
      | _ n_idx ih =>
        intro hn_lt
        let s : Fin d := ⟨n_idx, hn_lt⟩
        have hsplit : ∀ x : Fin d → Fin (B + 1),
            pSum x s = (x s : ℕ) + ∑ a ∈ Finset.univ.filter (· < s), (x a : ℕ) := fun x ↦ by
          have hset : Finset.univ.filter (· ≤ s) = insert s (Finset.univ.filter (· < s)) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨fun hle ↦ (lt_or_eq_of_le hle).elim Or.inr Or.inl,
              fun hor ↦ hor.elim le_of_eq le_of_lt⟩
          dsimp only [pSum]
          rw [hset, Finset.sum_insert (by simp)]
        have hlt_eq : (∑ a ∈ Finset.univ.filter (· < s), (x₁ a : ℕ)) =
            ∑ a ∈ Finset.univ.filter (· < s), (x₂ a : ℕ) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have has : (a : ℕ) < n_idx := (Finset.mem_filter.mp ha).2
          exact congrArg Fin.val (ih (a : ℕ) has a.isLt)
        have hps := hpSum_eq s
        rw [hsplit x₁, hsplit x₂, hlt_eq] at hps
        have hxs : (x₁ s : ℕ) = (x₂ s : ℕ) := by omega
        exact Fin.ext hxs
    funext s
    exact hrec (s : ℕ) s.isLt
  calc (B + 1) ^ d = Fintype.card (Fin d → Fin (B + 1)) := by simp
    _ ≤ Fintype.card _ := Fintype.card_le_of_injective ψ hψ

/-- Exact polynomial growth order $\Theta(i^{|z|-1})$ along every admissible residue class
$r + i|u|$ ($0 \le r < |u|$). -/
theorem isTheta_coeff_qBinSeries_periodic_of_hasAdmissibleResidue {α : Type*} [DecidableEq α]
    {u z : List α} (hu : u ≠ []) (hz : z ≠ []) {r : ℕ} (hr : r < u.length)
    (hadm : HasAdmissibleResidue u z r) :
    (fun i : ℕ ↦
        ((qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) : ℝ)) =Θ[Filter.atTop]
      fun i : ℕ ↦ (i : ℝ) ^ (z.length - 1) := by
  have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu
  have hz_pos : 1 ≤ z.length := List.length_pos_iff.mpr hz
  set d := z.length - 1
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (((2 * u.length + 1) ^ d : ℕ) : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop (z.length.choose 2 + 1)] with i hi
    have hbase : r + i * u.length + z.length.choose 2 + 1 ≤ (2 * u.length + 1) * i := by
      have h1 : r + 1 ≤ u.length * i := by
        calc r + 1 ≤ u.length := hr
          _ = u.length * 1 := (Nat.mul_one _).symm
          _ ≤ u.length * i := Nat.mul_le_mul_left u.length (by omega)
      nlinarith
    have hnat : (qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) ≤
        (2 * u.length + 1) ^ d * i ^ d := by
      calc (qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length)
          ≤ (r + i * u.length + z.length.choose 2 + 1) ^ d :=
            coeff_qBinSeries_le_pow_sub_one (periodicLeftWord u hu) hz (r + i * u.length)
        _ ≤ ((2 * u.length + 1) * i) ^ d := Nat.pow_le_pow_left hbase d
        _ = (2 * u.length + 1) ^ d * i ^ d := Nat.mul_pow _ _ _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg i) d)]
    exact_mod_cast hnat
  · obtain ⟨t, ht, hmod⟩ := hadm
    set B_int : ℤ := (∑ j : Fin z.length, (t j : ℤ)) +
      ((u.length : ℤ) - 1) * (z.length.choose 2 : ℤ) - (r : ℤ)
    have hB_dvd : (u.length : ℤ) ∣ B_int := by
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
      refine ⟨k + (z.length.choose 2 : ℤ), ?_⟩
      dsimp [B_int]
      linarith
    obtain ⟨q₀, hB_eq⟩ := hB_dvd
    refine Asymptotics.IsBigO.of_bound (((2 * z.length ^ 2) ^ d : ℕ) : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 * Int.natAbs q₀)] with i hi
    have hq₀_le : q₀ ≤ (Int.natAbs q₀ : ℤ) := Int.le_natAbs
    have hi_int : 2 * q₀ ≤ (i : ℤ) := by
      have : 2 * (Int.natAbs q₀ : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi
      linarith
    have hm_nonneg : 0 ≤ (i : ℤ) - q₀ := by
      have : 0 ≤ (Int.natAbs q₀ : ℤ) := Nat.cast_nonneg _
      linarith
    set m : ℕ := ((i : ℤ) - q₀).toNat
    have hm_eq : (m : ℤ) = (i : ℤ) - q₀ := Int.toNat_of_nonneg hm_nonneg
    have hi_le_2m : i ≤ 2 * m := by
      have : (i : ℤ) ≤ 2 * (m : ℤ) := by linarith
      exact_mod_cast this
    have hsum_m : (r + i * u.length) + z.length.choose 2 =
        (z.length.choose 2 + m) * u.length + ∑ j : Fin z.length, t j := by
      have hZ : (((r + i * u.length) + z.length.choose 2 : ℕ) : ℤ) =
          (((z.length.choose 2 + m) * u.length + ∑ j : Fin z.length, t j : ℕ) : ℤ) := by
        push_cast
        dsimp [B_int] at hB_eq
        rw [hm_eq]
        linarith
      exact_mod_cast hZ
    have hcard := card_le_orderedSumCount_periodic_of_sum_eq hu hz ht hsum_m
    have hsq_pos : 0 < z.length ^ 2 := by positivity
    have hm_lt : m < z.length ^ 2 * (m / z.length ^ 2 + 1) := by
      have hdiv := Nat.div_add_mod m (z.length ^ 2)
      have hrem : m % z.length ^ 2 < z.length ^ 2 := Nat.mod_lt m hsq_pos
      nlinarith
    have hi_le_prod : i ≤ 2 * z.length ^ 2 * (m / z.length ^ 2 + 1) := by nlinarith
    have hnat : i ^ d ≤
        (2 * z.length ^ 2) ^ d *
          (qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) := by
      calc i ^ d ≤ (2 * z.length ^ 2 * (m / z.length ^ 2 + 1)) ^ d :=
            Nat.pow_le_pow_left hi_le_prod d
        _ = (2 * z.length ^ 2) ^ d * (m / z.length ^ 2 + 1) ^ d := Nat.mul_pow _ _ _
        _ ≤ (2 * z.length ^ 2) ^ d *
              (qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) :=
            Nat.mul_le_mul_left _ hcard
    rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg i) d),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hnat

/-- For non-empty words $u, z$ and any $r$, the sequence $i \mapsto c_{r + i|u|}$ is eventually
zero if and only if $r$ is not an admissible residue for $(u, z)$. -/
theorem eventually_coeff_qBinSeries_periodic_eq_zero_iff {α : Type*} [DecidableEq α]
    {u z : List α} (hu : u ≠ []) (hz : z ≠ []) (r : ℕ) :
    (∀ᶠ i in Filter.atTop,
        (qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) = 0) ↔
      ¬ HasAdmissibleResidue u z r := by
  refine ⟨fun hev hadm ↦ ?_, fun hnot ↦ Filter.Eventually.of_forall fun i ↦ ?_⟩
  · have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu
    set N₀ := z.length * (u.length - 1) + (u.length - 1) * z.length.choose 2
    have hev_ne : ∀ᶠ i in Filter.atTop,
        (qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop N₀] with i hi
      have hge : N₀ ≤ r + i * u.length := by nlinarith
      rw [eventually_coeff_qBinSeries_periodic_ne_zero_iff hu hz hge,
        hasAdmissibleResidue_add_mul_length]
      exact hadm
    obtain ⟨i, hi_eq, hi_ne⟩ := (hev.and hev_ne).exists
    exact hi_ne hi_eq
  · apply coeff_qBinSeries_periodic_eq_zero_of_not_hasAdmissibleResidue hu
    rwa [hasAdmissibleResidue_add_mul_length]

/-- For non-empty words $u, z$ and $0 \le r < |u|$, the sequence $i \mapsto c_{r + i|u|}$ has
growth order $\Theta(i^{|z|-1})$ if and only if `HasAdmissibleResidue u z r` holds. -/
theorem isTheta_coeff_qBinSeries_periodic_iff {α : Type*} [DecidableEq α] {u z : List α}
    (hu : u ≠ []) (hz : z ≠ []) {r : ℕ} (hr : r < u.length) :
    ((fun i : ℕ ↦
          ((qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) : ℝ)) =Θ[Filter.atTop]
        fun i : ℕ ↦ (i : ℝ) ^ (z.length - 1)) ↔
      HasAdmissibleResidue u z r := by
  refine ⟨fun hTheta ↦ ?_,
    isTheta_coeff_qBinSeries_periodic_of_hasAdmissibleResidue hu hz hr⟩
  by_contra hnot
  obtain ⟨C, hC⟩ := hTheta.2.bound
  have hev : ∀ᶠ i : ℕ in Filter.atTop,
      ‖(i : ℝ) ^ (z.length - 1)‖ ≤
        C * ‖((qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) : ℝ)‖ := hC
  obtain ⟨i, hi1, hle⟩ := (Filter.eventually_ge_atTop 1 |>.and hev).exists
  have hzero : (qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) = 0 := by
    apply coeff_qBinSeries_periodic_eq_zero_of_not_hasAdmissibleResidue hu
    rwa [hasAdmissibleResidue_add_mul_length]
  rw [hzero] at hle
  simp only [Nat.cast_zero, norm_zero, mul_zero] at hle
  have hpos : (0 : ℝ) < ‖(i : ℝ) ^ (z.length - 1)‖ := by
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    rw [Real.norm_of_nonneg (pow_nonneg hi_pos.le _)]
    exact pow_pos hi_pos _
  linarith

/-- Periodic growth dichotomy theorem: for non-empty words $u, z$ and every residue
$r \in \{0, \ldots, |u|-1\}$, either $c_{r + i|u|} = 0$ for all $i$ (equivalently, eventually
zero, when `¬ HasAdmissibleResidue u z r`) or $i \mapsto c_{r + i|u|}$ grows as
$\Theta(i^{|z|-1})$ (when `HasAdmissibleResidue u z r`), and the two mutually exclusive behaviors
are completely determined by `HasAdmissibleResidue u z r`. -/
theorem thm_periodic_growth_dichotomy {α : Type*} [DecidableEq α] {u z : List α}
    (hu : u ≠ []) (hz : z ≠ []) {r : ℕ} (hr : r < u.length) :
    ((¬ HasAdmissibleResidue u z r ∧
        ∀ i : ℕ, (qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) = 0) ∨
      (HasAdmissibleResidue u z r ∧
        (fun i : ℕ ↦ ((qBinSeries (periodicLeftWord u hu) z).coeff
            (r + i * u.length) : ℝ)) =Θ[Filter.atTop]
          fun i : ℕ ↦ (i : ℝ) ^ (z.length - 1))) ∧
    ((∀ᶠ i in Filter.atTop,
        (qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) = 0) ↔
      ¬ HasAdmissibleResidue u z r) ∧
    (((fun i : ℕ ↦
          ((qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) : ℝ)) =Θ[Filter.atTop]
        fun i : ℕ ↦ (i : ℝ) ^ (z.length - 1)) ↔
      HasAdmissibleResidue u z r) := by
  refine ⟨?_, eventually_coeff_qBinSeries_periodic_eq_zero_iff hu hz r,
    isTheta_coeff_qBinSeries_periodic_iff hu hz hr⟩
  by_cases hadm : HasAdmissibleResidue u z r
  · exact Or.inr ⟨hadm, isTheta_coeff_qBinSeries_periodic_of_hasAdmissibleResidue hu hz hr hadm⟩
  · refine Or.inl ⟨hadm, fun i ↦ ?_⟩
    apply coeff_qBinSeries_periodic_eq_zero_of_not_hasAdmissibleResidue hu
    rwa [hasAdmissibleResidue_add_mul_length]

/-- Pure disjunction form of the periodic growth dichotomy along $r + i|u|$. -/
theorem periodic_growth_or {α : Type*} [DecidableEq α] {u z : List α}
    (hu : u ≠ []) (hz : z ≠ []) {r : ℕ} (hr : r < u.length) :
    (∀ᶠ i in Filter.atTop,
        (qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) = 0) ∨
      (fun i : ℕ ↦
          ((qBinSeries (periodicLeftWord u hu) z).coeff (r + i * u.length) : ℝ)) =Θ[Filter.atTop]
        fun i : ℕ ↦ (i : ℝ) ^ (z.length - 1) := by
  rcases (thm_periodic_growth_dichotomy hu hz hr).1 with ⟨_, hall⟩ | ⟨_, hTheta⟩
  · exact Or.inl (Filter.Eventually.of_forall hall)
  · exact Or.inr hTheta

end CongruenceAndGrowthDichotomy

/-! ### Worked vanishing and linear-growth example ($u = 0110$, $z = 01$) -/

section WorkedExample0110

/-- Classification of the four admissible suffix-length pairs $(t_0, t_1) \in \{1, 2\} \times
\{0, 3\}$ for $u = 0110$ (`[false, true, true, false]`) and $z = 01$ (`[false, true]`). -/
theorem isSuffixTuple_0110_01_iff (t : Fin ([false, true] : List Bool).length → ℕ) :
    IsSuffixTuple [false, true, true, false] [false, true] t ↔
      (t 0 = 1 ∨ t 0 = 2) ∧ (t 1 = 0 ∨ t 1 = 3) := by
  rw [isSuffixTuple_iff_getElem]
  constructor
  · intro h
    obtain ⟨h0_lt, h0_eq⟩ := h 0
    obtain ⟨h1_lt, h1_eq⟩ := h 1
    simp only [List.length_cons, List.length_nil] at h0_lt h1_lt h0_eq h1_eq
    refine ⟨?_, ?_⟩
    · have hcases0 : t 0 = 0 ∨ t 0 = 1 ∨ t 0 = 2 ∨ t 0 = 3 := by omega
      rcases hcases0 with h0 | h0 | h0 | h0 <;> simp_all
    · have hcases1 : t 1 = 0 ∨ t 1 = 1 ∨ t 1 = 2 ∨ t 1 = 3 := by omega
      rcases hcases1 with h1 | h1 | h1 | h1 <;> simp_all
  · rintro ⟨h0, h1⟩ j
    fin_cases j
    · rcases h0 with h0 | h0 <;> simp [h0]
    · rcases h1 with h1 | h1 <;> simp [h1]

/-- Residue $2$ modulo $4$ is not admissible for $u = 0110$ and $z = 01$. -/
theorem not_hasAdmissibleResidue_0110_01_two :
    ¬ HasAdmissibleResidue [false, true, true, false] [false, true] 2 := by
  decide

/-- Residue $0$ modulo $4$ is admissible for $u = 0110$ and $z = 01$ (witnessed by $(2, 3)$). -/
theorem hasAdmissibleResidue_0110_01_zero :
    HasAdmissibleResidue [false, true, true, false] [false, true] 0 := by
  decide

/-- Residue $1$ modulo $4$ is admissible for $u = 0110$ and $z = 01$ (witnessed by $(2, 0)$). -/
theorem hasAdmissibleResidue_0110_01_one :
    HasAdmissibleResidue [false, true, true, false] [false, true] 1 := by
  decide

/-- Residue $3$ modulo $4$ is admissible for $u = 0110$ and $z = 01$ (witnessed by $(1, 3)$). -/
theorem hasAdmissibleResidue_0110_01_three :
    HasAdmissibleResidue [false, true, true, false] [false, true] 3 := by
  decide

/-- Complete modulo-$4$ classification of admissible residues for $u = 0110$ and $z = 01$:
$n$ is admissible if and only if $n \bmod 4 \in \{0, 1, 3\}$. -/
theorem hasAdmissibleResidue_0110_01_iff (n : ℕ) :
    HasAdmissibleResidue [false, true, true, false] [false, true] n ↔
      n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 3 := by
  rw [← hasAdmissibleResidue_mod]
  change HasAdmissibleResidue [false, true, true, false] [false, true] (n % 4) ↔ _
  have hrem : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hrem with h | h | h | h <;> rw [h]
  · simp [hasAdmissibleResidue_0110_01_zero]
  · simp [hasAdmissibleResidue_0110_01_one]
  · simp [not_hasAdmissibleResidue_0110_01_two]
  · simp [hasAdmissibleResidue_0110_01_three]

/-- Exact vanishing $[q^{2 + 4n}]\mathfrak{s}_{(0110)^\omega, 01} = 0$ for every $n \ge 0$. -/
theorem coeff_qBinSeries_0110_01_two_add_four_mul (n : ℕ) :
    (qBinSeries (periodicLeftWord [false, true, true, false] (by decide))
      [false, true]).coeff (2 + 4 * n) = 0 := by
  apply coeff_qBinSeries_periodic_eq_zero_of_not_hasAdmissibleResidue
  have hlen : ([false, true, true, false] : List Bool).length = 4 := rfl
  rw [mul_comm 4 n, ← hlen, hasAdmissibleResidue_add_mul_length]
  exact not_hasAdmissibleResidue_0110_01_two

/-- Linear growth $\Theta(i)$ of $[q^{r + 4i}]\mathfrak{s}_{(0110)^\omega, 01}$ along each of the
three non-vanishing residue classes $r \in \{0, 1, 3\}$ modulo $4$. -/
theorem isTheta_coeff_qBinSeries_0110_01_of_mem {r : ℕ} (hr : r = 0 ∨ r = 1 ∨ r = 3) :
    (fun i : ℕ ↦
        ((qBinSeries (periodicLeftWord [false, true, true, false] (by decide))
          [false, true]).coeff (r + 4 * i) : ℝ)) =Θ[Filter.atTop]
      fun i : ℕ ↦ (i : ℝ) := by
  have hadm : HasAdmissibleResidue [false, true, true, false] [false, true] r := by
    rcases hr with rfl | rfl | rfl
    · exact hasAdmissibleResidue_0110_01_zero
    · exact hasAdmissibleResidue_0110_01_one
    · exact hasAdmissibleResidue_0110_01_three
  have hr_lt : r < ([false, true, true, false] : List Bool).length := by
    rcases hr with rfl | rfl | rfl <;> decide
  have hTheta := isTheta_coeff_qBinSeries_periodic_of_hasAdmissibleResidue
    (u := [false, true, true, false]) (z := [false, true]) (by decide) (by decide) hr_lt hadm
  simpa [mul_comm] using hTheta

end WorkedExample0110

end Papers.arxiv_2402_05657
