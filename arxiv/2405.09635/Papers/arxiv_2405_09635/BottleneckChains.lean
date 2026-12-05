module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Michael C.
   Wigal, "On the number of $P$-free set systems for tree posets $P$", arXiv:2405.09635 (v2),
   https://arxiv.org/abs/2405.09635, DOI: https://doi.org/10.1007/s11083-025-09697-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09635.BoolMaxChains

/-!
# Bottleneck Marker Subchains and Bad Marked-Chain Counting (Lemma 2.10)

This module formalizes top-$s$ marker prefixes, bottleneck sets, and the double-counting upper
bound on bad $(k, a)$-marked chains (`card_badMarkedChains_le`) used in the inductive step of
Lemma 2.10 of `arXiv:2405.09635v2` (*On the number of $P$-free set
systems for tree posets $P$* by József Balogh, Ramon I. Garcia, and Michael C. Wigal), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_09635.topMarkersOf`: the $s$ largest markers of a marked chain pair
  $(M, S)$.
* `Papers.arxiv_2405_09635.IsBottleneckSet`: bottleneck property of an $s$-chain $B$ with
  respect to $\mathcal{F}$ and $\mathcal{L}$, witnessed by a small subfamily
  $\mathcal{S} \subseteq \{X \in \mathcal{F} : X \subseteq b_{\min},\ |X| + a \le |b_{\min}|\}$
  intersecting the lower markers of every chain in $\mathcal{L}$ whose top $s$ markers equal $B$.
* `Papers.arxiv_2405_09635.exists_isBottleneckSet_witness`: non-degenerate witness for
  `IsBottleneckSet`.
* `Papers.arxiv_2405_09635.card_badMarkedChains_le`: upper bound
  $|\mathcal{L}_{\mathrm{bad}}| \le \frac{a! \alpha^{-a} p}{n^a} \binom{K}{k}^2 n!$ on the
  number of bad $(k, a)$-marked chains in $\mathcal{L}$.

## Source correspondence

* `PFree_Revision.tex` (`arXiv:2405.09635v2`):
  * `\label{lem:AuxSupersat1}` (lines 325–372): `topMarkersOf`, `IsBottleneckSet`,
    `exists_isBottleneckSet_witness`, `card_badMarkedChains_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_09635

open Finset

private lemma card_finset_fin_le {n : ℕ} (F : Finset (Fin n)) : #F ≤ n := by
  simpa using F.card_le_univ

private lemma pow_le_choose_add_mul_factorial (f a : ℕ) :
    f ^ a ≤ (f + a).choose a * a.factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hid := Nat.add_one_mul_choose_eq (f + a) a
    rw [pow_succ', ← Nat.add_assoc, show (f + a + 1).choose (a + 1) * (a + 1).factorial =
      (f + a + 1) * ((f + a).choose a * a.factorial) by
      rw [Nat.factorial_succ, ← Nat.mul_assoc, ← hid]; ring]
    exact Nat.mul_le_mul (by omega) ih

private lemma choose_lt_choose_of_lt_half {K s k : ℕ} (hsk : s < k) (hkK : 2 * k ≤ K) :
    K.choose s < K.choose k := by
  have hstep : ∀ {r : ℕ}, 2 * (r + 1) ≤ K → K.choose r < K.choose (r + 1) := fun {r} hrK ↦ by
    have hid : (K - r) * K.choose r = (r + 1) * K.choose (r + 1) := by
      have := Nat.choose_succ_right_eq K r; linarith
    exact lt_of_mul_lt_mul_left (a := r + 1)
      (by rw [← hid]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.choose_pos (by omega)))
      (Nat.zero_le _)
  induction k with
  | zero => omega
  | succ k' ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hsk) with rfl | hlt
    · exact hstep hkK
    · exact (ih hlt (by omega)).trans (hstep hkK)

private def HasSubAt {n K : ℕ} (ℱ : Finset (Finset (Fin n))) (R : Finset (Fin K))
    (M B : Finset (Finset (Fin n))) : Prop :=
  ∃ (hZ : IsChain (· ⊆ ·) ((M ∩ ℱ : Finset _) : Set (Finset (Fin n))))
    (hR : ∀ r ∈ R, r.1 < #(M ∩ ℱ)),
    R.attach.image (fun r ↦ chainDescEnum (M ∩ ℱ) hZ ⟨r.1.1, hR r.1 r.2⟩) = B

private lemma hasSubAt_unique {n K : ℕ} {ℱ : Finset (Finset (Fin n))} {R : Finset (Fin K)}
    {M B₁ B₂ : Finset (Finset (Fin n))} (h₁ : HasSubAt ℱ R M B₁) (h₂ : HasSubAt ℱ R M B₂) :
    B₁ = B₂ := by
  obtain ⟨_, _, rfl⟩ := h₁; obtain ⟨_, _, rfl⟩ := h₂; rfl

private lemma mem_of_hasSubAt {n K : ℕ} {ℱ : Finset (Finset (Fin n))} {R : Finset (Fin K)}
    {M B : Finset (Finset (Fin n))} {b : Finset (Fin n)} (hb : b ∈ B) (h : HasSubAt ℱ R M B) :
    b ∈ M := by
  obtain ⟨hZ, _, rfl⟩ := h
  obtain ⟨_, _, rfl⟩ := mem_image.mp hb
  exact (mem_inter.mp (chainDescEnum_mem hZ _)).1

private lemma hasSubAt_of_upper_eq {n K : ℕ} {ℱ : Finset (Finset (Fin n))}
    {R : Finset (Fin K)} {B : Finset (Finset (Fin n))} {bMin : Finset (Fin n)}
    (hbMin_le : ∀ Y ∈ B, bMin ⊆ Y) {M₁ M₂ : Finset (Finset (Fin n))}
    (hZ₂ : IsChain (· ⊆ ·) ((M₂ ∩ ℱ : Finset _) : Set (Finset (Fin n))))
    (hupper_eq : ∀ X : Finset (Fin n), #bMin ≤ #X → (X ∈ M₁ ∩ ℱ ↔ X ∈ M₂ ∩ ℱ))
    (h1 : HasSubAt ℱ R M₁ B) : HasSubAt ℱ R M₂ B := by
  obtain ⟨hZ₁, hR₁, hB_eq⟩ := h1
  let f₁ : {x : Fin K // x ∈ R} → Finset (Fin n) :=
    fun x ↦ chainDescEnum (M₁ ∩ ℱ) hZ₁ ⟨x.1.1, hR₁ x.1 x.2⟩
  have hmatch : ∀ r (hr : r ∈ R), ∃ (hr₂ : r.1 < #(M₂ ∩ ℱ)),
      chainDescEnum (M₂ ∩ ℱ) hZ₂ ⟨r.1, hr₂⟩ = f₁ ⟨r, hr⟩ := by
    intro r hr
    set A := f₁ ⟨r, hr⟩
    have hAB : A ∈ B := hB_eq ▸ mem_image_of_mem f₁ (mem_attach R ⟨r, hr⟩)
    have hbA : #bMin ≤ #A := Finset.card_le_card (hbMin_le A hAB)
    have hAZ₂ : A ∈ M₂ ∩ ℱ := (hupper_eq A hbA).mp (chainDescEnum_mem hZ₁ ⟨r.1, hR₁ r hr⟩)
    obtain ⟨j, hj⟩ : A ∈ Set.range (chainDescEnum (M₂ ∩ ℱ) hZ₂) :=
      (range_chainDescEnum hZ₂).symm ▸ hAZ₂
    have hfeq : (M₂ ∩ ℱ).filter (fun Y ↦ A ⊂ Y) = (M₁ ∩ ℱ).filter (fun Y ↦ A ⊂ Y) := by
      ext Y; simp only [mem_filter]
      refine ⟨fun ⟨hY, hss⟩ ↦ ⟨(hupper_eq Y (hbA.trans (Finset.card_lt_card hss).le)).mpr hY, hss⟩,
        fun ⟨hY, hss⟩ ↦ ⟨(hupper_eq Y (hbA.trans (Finset.card_lt_card hss).le)).mp hY, hss⟩⟩
    have hcj := card_filter_ssubset_of_strictAnti (chainDescEnum_strictAnti hZ₂)
      (range_chainDescEnum hZ₂) j
    have hcr := card_filter_ssubset_of_strictAnti (chainDescEnum_strictAnti hZ₁)
      (range_chainDescEnum hZ₁) ⟨r.1, hR₁ r hr⟩
    rw [hj, hfeq, show A = chainDescEnum (M₁ ∩ ℱ) hZ₁ ⟨r.1, hR₁ r hr⟩ from rfl, hcr] at hcj
    refine ⟨hcj ▸ j.2, ?_⟩
    exact (congrArg (chainDescEnum (M₂ ∩ ℱ) hZ₂) (Fin.ext (show r.1 = j.1 from hcj))).trans hj
  refine ⟨hZ₂, fun r hr ↦ let ⟨hr₂, _⟩ := hmatch r hr; hr₂, ?_⟩
  rw [← hB_eq]
  exact image_congr fun ⟨r, hr⟩ _ ↦ let ⟨_, heq⟩ := hmatch r hr; heq

/-- The $s$ largest marker sets of a marked chain `p = (M, S)`: elements `X ∈ S` with fewer than
`s` sets of `S` strictly above them. -/
def topMarkersOf {n : ℕ} (s : ℕ)
    (p : Finset (Finset (Fin n)) × Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  p.2.filter fun X ↦ #(p.2.filter fun Y ↦ X ⊂ Y) < s

/-- Definitional unfolding of `topMarkersOf`. -/
theorem topMarkersOf_def {n : ℕ} (s : ℕ)
    (p : Finset (Finset (Fin n)) × Finset (Finset (Fin n))) :
    topMarkersOf s p = p.2.filter fun X ↦ #(p.2.filter fun Y ↦ X ⊂ Y) < s := by
  rfl

@[simp, grind =]
lemma mem_topMarkersOf {n : ℕ} {s : ℕ}
    {p : Finset (Finset (Fin n)) × Finset (Finset (Fin n))} {X : Finset (Fin n)} :
    X ∈ topMarkersOf s p ↔ X ∈ p.2 ∧ #(p.2.filter fun Y ↦ X ⊂ Y) < s := by
  simp [topMarkersOf_def]

/-- When `p.2` is the range of a strictly decreasing sequence `F : Fin k → Finset (Fin n)`,
`topMarkersOf s p` is the image of `{i : Fin k | i < s}` under `F`. -/
theorem topMarkersOf_eq_image {n k s : ℕ}
    {p : Finset (Finset (Fin n)) × Finset (Finset (Fin n))} {F : Fin k → Finset (Fin n)}
    (hF : StrictAnti F) (hr : Set.range F = (p.2 : Set (Finset (Fin n)))) :
    topMarkersOf s p = (Finset.univ.filter fun i : Fin k ↦ i.1 < s).image F := by
  have hp2 : p.2 = Finset.univ.image F := by ext X; simpa using (Set.ext_iff.mp hr X).symm
  have hcount := card_filter_ssubset_of_strictAnti hF hr
  ext X
  rw [topMarkersOf_def, mem_filter]
  simp only [mem_image, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨hXp, hlt⟩ ↦ ?_, fun ⟨i, hlt, hX⟩ ↦ ?_⟩
  · rw [hp2, mem_image] at hXp; obtain ⟨i, _, rfl⟩ := hXp
    rw [hcount i] at hlt; exact ⟨i, hlt, rfl⟩
  · subst hX; rw [hcount i, hp2]; exact ⟨mem_image_of_mem F (mem_univ i), hlt⟩

/-- A chain `B` of $s$ sets in $\mathcal{F}$ with minimum $b_{\min}$ is a *bottleneck*
(with respect to $\mathcal{F}$, `pCard`, and $\mathcal{L}$) if there exists a witness family
$\mathcal{S} \subseteq \{X \in \mathcal{F} : X \subseteq b_{\min} \land |X| + a \le |b_{\min}|\}$
of size at most `pCard` intersecting `p.2 \ B` for every `p ∈ ℒ` whose top $s$ markers equal `B`.
-/
def IsBottleneckSet {n a pCard s : ℕ} (ℱ : Finset (Finset (Fin n)))
    (ℒ : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n))))
    (B : Finset (Finset (Fin n))) : Prop :=
  #B = s ∧ IsChain (· ⊆ ·) (B : Set (Finset (Fin n))) ∧ B ⊆ ℱ ∧
    ∃ bMin ∈ B, (∀ Y ∈ B, bMin ⊆ Y) ∧
      ∃ S ⊆ ℱ.filter (fun X ↦ X ⊆ bMin ∧ #X + a ≤ #bMin),
        #S ≤ pCard ∧ ∀ p ∈ ℒ, topMarkersOf s p = B → ¬ Disjoint S (p.2 \ B)

/-- Definitional unfolding of `IsBottleneckSet`. -/
theorem isBottleneckSet_def {n a pCard s : ℕ} (ℱ : Finset (Finset (Fin n)))
    (ℒ : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n))))
    (B : Finset (Finset (Fin n))) :
    IsBottleneckSet (a := a) (pCard := pCard) (s := s) ℱ ℒ B =
      (#B = s ∧ IsChain (· ⊆ ·) (B : Set (Finset (Fin n))) ∧ B ⊆ ℱ ∧
        ∃ bMin ∈ B, (∀ Y ∈ B, bMin ⊆ Y) ∧
          ∃ S ⊆ ℱ.filter (fun X ↦ X ⊆ bMin ∧ #X + a ≤ #bMin),
            #S ≤ pCard ∧ ∀ p ∈ ℒ, topMarkersOf s p = B → ¬ Disjoint S (p.2 \ B)) := by
  rfl

@[simp, grind =]
lemma isBottleneckSet_iff {n a pCard s : ℕ} {ℱ : Finset (Finset (Fin n))}
    {ℒ : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n)))}
    {B : Finset (Finset (Fin n))} :
    IsBottleneckSet (a := a) (pCard := pCard) (s := s) ℱ ℒ B ↔
      (#B = s ∧ IsChain (· ⊆ ·) (B : Set (Finset (Fin n))) ∧ B ⊆ ℱ ∧
        ∃ bMin ∈ B, (∀ Y ∈ B, bMin ⊆ Y) ∧
          ∃ S ⊆ ℱ.filter (fun X ↦ X ⊆ bMin ∧ #X + a ≤ #bMin),
            #S ≤ pCard ∧ ∀ p ∈ ℒ, topMarkersOf s p = B → ¬ Disjoint S (p.2 \ B)) := by
  rfl

/-- Non-degenerate witness for `IsBottleneckSet` (`n = 3`, `a = 1`, `pCard = 1`, `s = 2`). -/
theorem exists_isBottleneckSet_witness :
    ∃ (ℱ : Finset (Finset (Fin 3)))
      (ℒ : Finset (Finset (Finset (Fin 3)) × Finset (Finset (Fin 3))))
      (B : Finset (Finset (Fin 3))),
      ℒ.Nonempty ∧
      IsBottleneckSet (a := 1) (pCard := 1) (s := 2) ℱ ℒ B := by
  let ℱ : Finset (Finset (Fin 3)) := {{0, 1, 2}, {0, 1}, {0}}
  let p : Finset (Finset (Fin 3)) × Finset (Finset (Fin 3)) :=
    (permMaxChain (Equiv.refl (Fin 3)), ℱ)
  let B : Finset (Finset (Fin 3)) := {{0, 1, 2}, {0, 1}}
  refine ⟨ℱ, {p}, B, singleton_nonempty p, ?_⟩
  refine ⟨by decide, ?_, by decide, {0, 1}, by decide, by decide, {{0}}, ?_, by decide, ?_⟩
  · intro X hX Y hY _
    simp only [B, mem_coe, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> decide
  · decide
  · intro q hq _
    rw [mem_singleton.mp hq]
    decide

/-- Upper bound on the number of bad $(k, a)$-marked chains in
$\mathcal{L} \subseteq \mathrm{markedChainsIn}(n, k, a, \mathcal{F})$: if $0 < n$, $s < k$,
$2k \le K$, $\alpha > 0$, every $F \in \mathcal{F}$ has $|F| \ge \alpha n$, and every maximal
chain of $2^{[n]}$ meets $\mathcal{F}$ in at most $K$ sets, then the number of chains in
$\mathcal{L}$ whose top $s$ markers form a bottleneck set (with witness bound `pCard`) is at
most $\frac{a! \alpha^{-a} p_{\mathrm{card}}}{n^a} \binom{K}{k}^2 n!$. -/
theorem card_badMarkedChains_le {n k a K s pCard : ℕ}
    (hn : 0 < n) (hsk : s < k) (hkK : 2 * k ≤ K)
    {α : ℝ} (hα : 0 < α) {ℱ : Finset (Finset (Fin n))}
    (hℱ_low : ∀ F ∈ ℱ, α * (n : ℝ) ≤ (#F : ℝ))
    (hK_max : ∀ M : Finset (Finset (Fin n)),
      IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n))) → #(M ∩ ℱ) ≤ K)
    {ℒ : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n)))}
    (hℒ_sub : ℒ ⊆ markedChainsIn n k a ℱ)
    [DecidablePred fun p ↦
      IsBottleneckSet (a := a) (pCard := pCard) (s := s) ℱ ℒ (topMarkersOf s p)] :
    (#(ℒ.filter fun p ↦
        IsBottleneckSet (a := a) (pCard := pCard) (s := s) ℱ ℒ (topMarkersOf s p)) : ℝ) ≤
      (((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) * (pCard : ℝ)) *
        ((K.choose k : ℝ) ^ 2) * (n.factorial : ℝ) := by
  set ℒ_bad := ℒ.filter fun p ↦
    IsBottleneckSet (a := a) (pCard := pCard) (s := s) ℱ ℒ (topMarkersOf s p)
  classical
  set c : ℝ := (a.factorial : ℝ) * α ^ (-(a : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_nonneg : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hα.le _)
  let M_bad := (boolMaxChains n).filter fun M ↦ ∃ p ∈ ℒ_bad, p.1 = M
  have hℒ_le_M : #ℒ_bad ≤ #M_bad * K.choose k := by
    have hpart : ℒ_bad = M_bad.biUnion fun M ↦ ℒ_bad.filter fun p ↦ p.1 = M := by
      ext p; simp only [mem_biUnion, mem_filter, M_bad, mem_boolMaxChains]
      refine ⟨fun hp ↦ ?_, fun ⟨_, _, hp, _⟩ ↦ hp⟩
      have hmc := (mem_markedChainsIn.mp (hℒ_sub (mem_filter.mp hp).1)).1
      exact ⟨p.1, ⟨(isMarkedChain_def n k a p ▸ hmc).1, ⟨p, hp, rfl⟩⟩, hp, rfl⟩
    rw [hpart]; refine card_biUnion_le.trans ?_
    calc ∑ M ∈ M_bad, #(ℒ_bad.filter fun p ↦ p.1 = M)
        ≤ ∑ _M ∈ M_bad, K.choose k := sum_le_sum fun M hM ↦ by
            have hmax := mem_boolMaxChains.mp (mem_filter.mp hM).1
            have hinj : #(ℒ_bad.filter fun p ↦ p.1 = M) ≤
                #(Finset.powersetCard k (M ∩ ℱ)) := by
              refine Finset.card_le_card_of_injOn Prod.snd (fun p hp ↦ ?_)
                (fun _ hp₁ _ hp₂ hsnd ↦ Prod.ext
                  ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm) hsnd)
              obtain ⟨hmc, hsubℱ⟩ := mem_markedChainsIn.mp
                (hℒ_sub (mem_filter.mp (mem_filter.mp hp).1).1)
              have hc_p := hmc.card_markers; rw [isMarkedChain_def] at hmc
              exact mem_powersetCard.mpr ⟨subset_inter ((mem_filter.mp hp).2 ▸ hmc.2.1) hsubℱ, hc_p⟩
            rw [card_powersetCard] at hinj
            exact hinj.trans (Nat.choose_le_choose k (hK_max M hmax))
      _ = #M_bad * K.choose k := by simp
  let ℬ := (Finset.univ : Finset (Finset (Finset (Fin n)))).filter
    (IsBottleneckSet (a := a) (pCard := pCard) (s := s) ℱ ℒ)
  choose bMin hbMin_B hbMin_sub witS hwit_sub hwit_card hwit_hit using
    fun B (hB : B ∈ ℬ) ↦ (isBottleneckSet_iff.mp (mem_filter.mp hB).2).2.2.2
  let Rs := Finset.powersetCard s (Finset.univ : Finset (Fin K))
  have hM_sub_R : M_bad ⊆ Rs.biUnion fun R ↦ ℬ.attach.biUnion fun ⟨B, hB⟩ ↦
      (boolMaxChains n).filter fun M ↦ HasSubAt ℱ R M B ∧ ¬ Disjoint (witS B hB) M := by
    intro M hM; obtain ⟨hM_max, p, hp_bad, rfl⟩ := mem_filter.mp hM
    rw [mem_boolMaxChains] at hM_max; obtain ⟨hpℒ, hp_bot⟩ := mem_filter.mp hp_bad
    obtain ⟨hmc, hsubℱ⟩ := mem_markedChainsIn.mp (hℒ_sub hpℒ); rw [isMarkedChain_def] at hmc
    set B := topMarkersOf s p; have hB_mem : B ∈ ℬ := mem_filter.mpr ⟨mem_univ _, hp_bot⟩
    set Z := p.1 ∩ ℱ
    have hB_sub_Z : B ⊆ Z := (filter_subset _ _).trans (subset_inter hmc.2.1 hsubℱ)
    have hZ_ch : IsChain (· ⊆ ·) (Z : Set (Finset (Fin n))) :=
      hM_max.1.mono fun _ hx ↦ (mem_inter.mp hx).1
    have hZ_le_K : #Z ≤ K := hK_max p.1 hM_max
    let idxZ : Finset (Fin #Z) := Finset.univ.filter fun j : Fin #Z ↦ chainDescEnum Z hZ_ch j ∈ B
    let embZK : Fin #Z ↪ Fin K := ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hZ_le_K⟩,
      fun _ _ h ↦ Fin.ext (congrArg (@Fin.val K) h)⟩
    let R : Finset (Fin K) := idxZ.map embZK
    have hB_img : idxZ.image (chainDescEnum Z hZ_ch) = B := by
      ext X; simp only [idxZ, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨j, hj, hX⟩ ↦ hX ▸ hj, fun hXB ↦ ?_⟩
      obtain ⟨j, rfl⟩ : X ∈ Set.range (chainDescEnum Z hZ_ch) :=
        (range_chainDescEnum hZ_ch).symm ▸ hB_sub_Z hXB
      exact ⟨j, hXB, rfl⟩
    have hR_card : #R = s := by
      rw [← (isBottleneckSet_iff.mp hp_bot).1, ← hB_img,
        card_image_of_injective _ (chainDescEnum_strictAnti hZ_ch).injective]
      exact card_map embZK
    have hcR_eq : HasSubAt ℱ R p.1 B := by
      refine ⟨hZ_ch, fun r hr ↦ by obtain ⟨j, _, rfl⟩ := mem_map.mp hr; exact j.2, ?_⟩
      rw [← hB_img]; ext X; simp only [mem_image, mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨_, hr, hrX⟩ ↦ by obtain ⟨j, hj, rfl⟩ := mem_map.mp hr; exact ⟨j, hj, hrX⟩,
        fun ⟨j, hj, hjX⟩ ↦ ⟨embZK j, mem_map_of_mem embZK hj, hjX⟩⟩
    exact mem_biUnion.mpr ⟨R, mem_powersetCard_univ.mpr hR_card,
      mem_biUnion.mpr ⟨⟨B, hB_mem⟩, mem_attach _ _, mem_filter.mpr ⟨mem_boolMaxChains.mpr hM_max,
        hcR_eq, fun hdisj ↦ hwit_hit B hB_mem p hpℒ rfl (hdisj.mono_right (sdiff_subset.trans
          hmc.2.1))⟩⟩⟩
  have hF_ratio : ∀ (b F : Finset (Fin n)), F ∈ ℱ → F ⊆ b → #F + a ≤ #b →
      (((#F).factorial * (#b - #F).factorial : ℕ) : ℝ) ≤
        ((#b).factorial : ℝ) * (c / (n : ℝ) ^ a) := fun b F hFℱ _ hFa ↦ by
    have hαn_pos : 0 < α * (n : ℝ) := mul_pos hα hn_pos
    have hpow_le : (α * (n : ℝ)) ^ a ≤ ((#F + a).choose a * a.factorial : ℕ) :=
      (pow_le_pow_left₀ hαn_pos.le (hℱ_low F hFℱ) a).trans
        (by exact_mod_cast pow_le_choose_add_mul_factorial #F a)
    have hch_le : (#F + a).choose a ≤ (#b).choose #F := by
      rw [← Nat.choose_symm_add]; exact Nat.choose_le_choose #F hFa
    have hid_b := Nat.choose_mul_factorial_mul_factorial (by omega : #F ≤ #b)
    have hmul_ineq : (((#F).factorial * (#b - #F).factorial : ℕ) : ℝ) * (α * (n : ℝ)) ^ a ≤
        ((#b).factorial : ℝ) * (a.factorial : ℝ) := by
      calc (((#F).factorial * (#b - #F).factorial : ℕ) : ℝ) * (α * (n : ℝ)) ^ a
          ≤ (((#F).factorial * (#b - #F).factorial : ℕ) : ℝ) *
              (((#F + a).choose a * a.factorial : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
        _ ≤ (((#F).factorial * (#b - #F).factorial : ℕ) : ℝ) *
              (((#b).choose #F * a.factorial : ℕ) : ℝ) := by gcongr
        _ = ((#b).factorial : ℝ) * (a.factorial : ℝ) := by
              rw [← hid_b]; push_cast; ring
    rw [show c / (n : ℝ) ^ a = (a.factorial : ℝ) / (α * (n : ℝ)) ^ a by
        rw [show c = (a.factorial : ℝ) * α ^ (-(a : ℝ)) from rfl,
          Real.rpow_neg hα.le, Real.rpow_natCast, mul_pow]; field_simp [hα.ne', hn_pos.ne'],
      mul_div_assoc', le_div_iff₀ (pow_pos hαn_pos a)]
    exact hmul_ineq
  have hR_bound : ∀ R ∈ Rs, ∀ B (hB : B ∈ ℬ),
      let EB := (boolMaxChains n).filter fun M ↦ HasSubAt ℱ R M B
      (#((boolMaxChains n).filter fun M ↦ HasSubAt ℱ R M B ∧ ¬ Disjoint (witS B hB) M) : ℝ) ≤
        (#EB : ℝ) * ((c / (n : ℝ) ^ a) * (pCard : ℝ)) := by
    intro R _ B hB EB
    set b := bMin B hB; have hbB : b ∈ B := hbMin_B B hB; have hb_sub := hbMin_sub B hB
    have hEB_eq : EB = (boolMaxChains n).filter fun M ↦ b ∈ M ∧ HasSubAt ℱ R M B := by
      ext M; simp only [EB, mem_filter]
      exact ⟨fun ⟨hM, hsub⟩ ↦ ⟨hM, mem_of_hasSubAt hbB hsub, hsub⟩,
        fun ⟨hM, _, hsub⟩ ↦ ⟨hM, hsub⟩⟩
    have hbad_sub : ((boolMaxChains n).filter fun M ↦
        HasSubAt ℱ R M B ∧ ¬ Disjoint (witS B hB) M) ⊆
        (witS B hB).biUnion fun F ↦ EB.filter fun M ↦ F ∈ M := fun M hM ↦ by
      obtain ⟨hMc, hEq, hnd⟩ := mem_filter.mp hM
      obtain ⟨F, hFS, hFM⟩ := Finset.not_disjoint_iff.mp hnd
      exact mem_biUnion.mpr ⟨F, hFS, mem_filter.mpr ⟨mem_filter.mpr ⟨hMc, hEq⟩, hFM⟩⟩
    have hupper : ∀ M₁ M₂ : Finset (Finset (Fin n)),
        IsMaxChain (· ⊆ ·) (M₁ : Set (Finset (Fin n))) →
        IsMaxChain (· ⊆ ·) (M₂ : Set (Finset (Fin n))) →
        b ∈ M₁ → b ∈ M₂ → (∀ X : Finset (Fin n), #b ≤ #X → (X ∈ M₁ ↔ X ∈ M₂)) →
        (HasSubAt ℱ R M₁ B ↔ HasSubAt ℱ R M₂ B) := fun M₁ M₂ hM₁ hM₂ _ _ hup ↦
      ⟨hasSubAt_of_upper_eq hb_sub (hM₂.1.mono fun _ hx ↦ (mem_inter.mp hx).1)
          fun X hX ↦ by simp only [mem_inter, hup X hX],
        hasSubAt_of_upper_eq hb_sub (hM₁.1.mono fun _ hx ↦ (mem_inter.mp hx).1)
          fun X hX ↦ by simp only [mem_inter, hup X hX]⟩
    have hF_le : ∀ F ∈ witS B hB,
        (#(EB.filter fun M ↦ F ∈ M) : ℝ) ≤ (#EB : ℝ) * (c / (n : ℝ) ^ a) := fun F hFS ↦ by
      have hf_prop := mem_filter.mp (hwit_sub B hB hFS)
      have hid := card_boolMaxChains_filter_mem_of_upper_invariant (fun M ↦ HasSubAt ℱ R M B)
        hf_prop.2.1 hupper
      rw [← hEB_eq] at hid
      have hidR : (#(EB.filter fun M ↦ F ∈ M) : ℝ) * ((#b).factorial : ℝ) =
          (#EB : ℝ) * (((#F).factorial * (#b - #F).factorial : ℕ) : ℝ) := by exact_mod_cast hid
      have hmul : (#(EB.filter fun M ↦ F ∈ M) : ℝ) * ((#b).factorial : ℝ) ≤
          ((#EB : ℝ) * (c / (n : ℝ) ^ a)) * ((#b).factorial : ℝ) := by
        rw [hidR, mul_assoc (#EB : ℝ), mul_comm (c / (n : ℝ) ^ a) ((#b).factorial : ℝ)]
        exact mul_le_mul_of_nonneg_left (hF_ratio b F hf_prop.1 hf_prop.2.1 hf_prop.2.2)
          (Nat.cast_nonneg _)
      exact le_of_mul_le_mul_right hmul (Nat.cast_pos.mpr (Nat.factorial_pos _))
    calc (#((boolMaxChains n).filter fun M ↦
          HasSubAt ℱ R M B ∧ ¬ Disjoint (witS B hB) M) : ℝ)
        ≤ (#((witS B hB).biUnion fun F ↦ EB.filter fun M ↦ F ∈ M) : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hbad_sub)
      _ ≤ ∑ F ∈ witS B hB, (#(EB.filter fun M ↦ F ∈ M) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _F ∈ witS B hB, (#EB : ℝ) * (c / (n : ℝ) ^ a) := sum_le_sum hF_le
      _ = (#(witS B hB) : ℝ) * ((#EB : ℝ) * (c / (n : ℝ) ^ a)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (pCard : ℝ) * ((#EB : ℝ) * (c / (n : ℝ) ^ a)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hwit_card B hB))
              (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hc_nonneg (pow_pos hn_pos a).le))
      _ = (#EB : ℝ) * ((c / (n : ℝ) ^ a) * (pCard : ℝ)) := by ring
  have hM_bad_le : (#M_bad : ℝ) ≤
      (K.choose k : ℝ) * ((c / (n : ℝ) ^ a) * (pCard : ℝ)) * (n.factorial : ℝ) := calc
    (#M_bad : ℝ) ≤ ∑ R ∈ Rs, ∑ x ∈ ℬ.attach, (#((boolMaxChains n).filter fun M ↦
        HasSubAt ℱ R M x.1 ∧ ¬ Disjoint (witS x.1 x.2) M) : ℝ) :=
          (Nat.cast_le.mpr ((Finset.card_le_card hM_sub_R).trans card_biUnion_le)).trans
            (by rw [Nat.cast_sum]; exact sum_le_sum fun _ _ ↦ by exact_mod_cast card_biUnion_le)
    _ ≤ ∑ R ∈ Rs, ∑ x ∈ ℬ.attach, (#((boolMaxChains n).filter fun M ↦ HasSubAt ℱ R M x.1) : ℝ) *
          ((c / (n : ℝ) ^ a) * (pCard : ℝ)) :=
          sum_le_sum fun R hR ↦ sum_le_sum fun x _ ↦ hR_bound R hR x.1 x.2
    _ ≤ ∑ _R ∈ Rs, (n.factorial : ℝ) * ((c / (n : ℝ) ^ a) * (pCard : ℝ)) :=
          sum_le_sum fun R _ ↦ by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (div_nonneg hc_nonneg (pow_pos hn_pos a).le) (Nat.cast_nonneg _))
            rw [← Nat.cast_sum]; refine Nat.cast_le.mpr ?_
            let t : {x // x ∈ ℬ} → Finset (Finset (Finset (Fin n))) :=
              fun x ↦ (boolMaxChains n).filter fun M ↦ HasSubAt ℱ R M x.1
            have hdisj : (ℬ.attach : Set {x // x ∈ ℬ}).PairwiseDisjoint t := fun _ _ _ _ hne ↦
              Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
                hne (Subtype.ext (hasSubAt_unique (mem_filter.mp h₁).2 (mem_filter.mp h₂).2))
            rw [show (∑ x ∈ ℬ.attach, #((boolMaxChains n).filter fun M ↦ HasSubAt ℱ R M x.1)) =
              ∑ x ∈ ℬ.attach, #(t x) from rfl, ← card_biUnion hdisj, ← card_boolMaxChains n]
            exact Finset.card_le_card fun M hM ↦ by
              obtain ⟨_, _, hMx⟩ := mem_biUnion.mp hM; exact (mem_filter.mp hMx).1
    _ = (K.choose s : ℝ) * ((c / (n : ℝ) ^ a) * (pCard : ℝ)) * (n.factorial : ℝ) := by
          rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]; ring
    _ ≤ (K.choose k : ℝ) * ((c / (n : ℝ) ^ a) * (pCard : ℝ)) * (n.factorial : ℝ) := by
          have hlt := choose_lt_choose_of_lt_half hsk hkK
          have hnn : 0 ≤ ((c / (n : ℝ) ^ a) * (pCard : ℝ)) * (n.factorial : ℝ) :=
            mul_nonneg (mul_nonneg (div_nonneg hc_nonneg (pow_pos hn_pos a).le)
              (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          have : (K.choose s : ℝ) ≤ (K.choose k : ℝ) := Nat.cast_le.mpr hlt.le
          nlinarith
  calc (#ℒ_bad : ℝ) ≤ (#M_bad : ℝ) * (K.choose k : ℝ) := by exact_mod_cast hℒ_le_M
    _ ≤ ((K.choose k : ℝ) * ((c / (n : ℝ) ^ a) * (pCard : ℝ)) * (n.factorial : ℝ)) *
          (K.choose k : ℝ) := mul_le_mul_of_nonneg_right hM_bad_le (Nat.cast_nonneg _)
    _ = (((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) * (pCard : ℝ)) *
          ((K.choose k : ℝ) ^ 2) * (n.factorial : ℝ) := by ring

end Papers.arxiv_2405_09635
