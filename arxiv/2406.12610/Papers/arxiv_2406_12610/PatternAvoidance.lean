module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Cerbai, Anders Claesson, Bruce E.
   Sagan, "Modified difference ascent sequences and Fishburn structures", arXiv:2406.12610,
   https://arxiv.org/abs/2406.12610, DOI: https://doi.org/10.1016/j.disc.2025.114719. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12610.DifferenceFishburn
public import Papers.arxiv_2406_12610.DyckCluster
public import Papers.arxiv_2406_12610.PhiBijection

/-!
# Pattern Avoidance in $d$-Fishburn Permutations and Dyck-Factor Bijection

This module formalizes the bivincular pattern characterizations and Dyck-factor bijection from
Section 8 of Giulio Cerbai, Anders Claesson, and Bruce E. Sagan, *Modified difference ascent
sequences and Fishburn structures*, `arXiv:2406.12610` (`mda.tex`,
lines 2912–3029), under standard Lean axioms.

## Main declarations

- `ContainsSigmaPattern`, `AvoidsSigmaPattern`, `avoidsSigmaPattern_of_isDFishburn`,
  `isDFishburn_iff_avoidsSigmaPattern_of_le_one`, `isDFishburn_and_avoids213_iff`:
  bivincular pattern $\sigma_d = (d+2)|(d+3)12\dots d\overline{(d+1)}$, direct proof of
  $\mathcal{F}_d \subseteq \mathfrak{S}(\sigma_d)$ (`\eqref{FSs}`), equality for $d \le 1$, and
  $\mathcal{F}_d(213) = \mathfrak{S}(\sigma_d, 213)$.
- `incr_prefix`, `sigma_iff_factor`, `dFishburn213EquivDyckAvoid`: Lemmas 8.2–8.3 transferring
  $\sigma_d$-avoidance on $\mathfrak{S}_n(213)$ to avoidance of the contiguous Dyck factor
  $\mathrm{D}\mathrm{D}\mathrm{U}^{d+1}$ under `phiEquiv`.

## Formalization Notes

None (the display misprint at `mda.tex:3124` is handled in `EnumerativeSeries`).
-/

public section

namespace Papers.arxiv_2406_12610

open Combinatorics Function

/-! ### Bivincular pattern $\sigma_d$ and containment (`\eqref{FSs}`) -/

/-- Occurrence of the bivincular pattern $\sigma_d = (d+2)|(d+3)12\dots d\overline{(d+1)}$ in
`π : Equiv.Perm (Fin n)`: an ascent `π i < π ⟨i.val + 1, hi⟩`, a later entry `π j = π i - 1`
with `i + 1 < j`, and `d` increasing entries `π (u 0) < ... < π (u (d-1)) < π j` between
`i + 1` and `j`. -/
def ContainsSigmaPattern (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ (i : Fin n) (hi : i.val + 1 < n) (j : Fin n) (u : Fin d ↪o Fin n),
    i.val + 1 < j.val ∧ π i < π ⟨i.val + 1, hi⟩ ∧ (π j : ℕ) + 1 = (π i : ℕ) ∧
      (∀ r : Fin d, i.val + 1 < (u r).val ∧ (u r).val < j.val) ∧
      StrictMono (fun r ↦ π (u r)) ∧ ∀ r : Fin d, π (u r) < π j

theorem containsSigmaPattern_def (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ContainsSigmaPattern d π ↔
      ∃ (i : Fin n) (hi : i.val + 1 < n) (j : Fin n) (u : Fin d ↪o Fin n),
        i.val + 1 < j.val ∧ π i < π ⟨i.val + 1, hi⟩ ∧ (π j : ℕ) + 1 = (π i : ℕ) ∧
          (∀ r : Fin d, i.val + 1 < (u r).val ∧ (u r).val < j.val) ∧
          StrictMono (fun r ↦ π (u r)) ∧ ∀ r : Fin d, π (u r) < π j := by rfl

/-- Avoidance of the bivincular pattern $\sigma_d$ by `π : Equiv.Perm (Fin n)`. -/
def AvoidsSigmaPattern (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ContainsSigmaPattern d π

theorem avoidsSigmaPattern_def (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsSigmaPattern d π ↔ ¬ ContainsSigmaPattern d π := by rfl

@[simp, grind =] theorem avoidsSigmaPattern_iff (d : ℕ) {n : ℕ} {π : Equiv.Perm (Fin n)} :
    AvoidsSigmaPattern d π ↔ ¬ ContainsSigmaPattern d π := by rfl

/-- Computable decidability of `ContainsSigmaPattern d`. -/
instance instDecidablePredContainsSigmaPattern (d : ℕ) {n : ℕ} :
    DecidablePred (ContainsSigmaPattern d (n := n)) :=
  fun π ↦ decidable_of_iff
    (∃ (i : Fin n) (hi : i.val + 1 < n) (j : Fin n) (u : Fin d → Fin n),
      (∀ r₁ r₂ : Fin d, r₁ < r₂ → u r₁ < u r₂) ∧ i.val + 1 < j.val ∧
      π i < π ⟨i.val + 1, hi⟩ ∧ (π j : ℕ) + 1 = (π i : ℕ) ∧
      (∀ r : Fin d, i.val + 1 < (u r).val ∧ (u r).val < j.val) ∧
      (∀ r₁ r₂ : Fin d, r₁ < r₂ → π (u r₁) < π (u r₂)) ∧ ∀ r : Fin d, π (u r) < π j)
    ⟨fun ⟨i, hi, j, u, hsm, hij, hasc, hpred, hbet, hval, hlt⟩ ↦
      (containsSigmaPattern_def d π).mpr
        ⟨i, hi, j, OrderEmbedding.ofStrictMono u hsm, hij, hasc, hpred, hbet, hval, hlt⟩,
     fun h ↦ let ⟨i, hi, j, u, hij, hasc, hpred, hbet, hval, hlt⟩ :=
        (containsSigmaPattern_def d π).mp h
      ⟨i, hi, j, u, fun _ _ h ↦ u.strictMono h, hij, hasc, hpred, hbet,
        fun _ _ h ↦ hval h, hlt⟩⟩

/-- Computable decidability of `AvoidsSigmaPattern d`. -/
instance instDecidablePredAvoidsSigmaPattern (d : ℕ) {n : ℕ} :
    DecidablePred (AvoidsSigmaPattern d (n := n)) :=
  fun π ↦ decidable_of_iff (¬ ContainsSigmaPattern d π) (avoidsSigmaPattern_def d π).symm

private lemma exists_ascent_le_of_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : a.val < b.val) (hπ : π a < π b) :
    ∃ (t : Fin n) (ht : t.val + 1 < n),
      a.val ≤ t.val ∧ t.val < b.val ∧ π t < π ⟨t.val + 1, ht⟩ ∧ π t ≤ π a := by
  obtain ⟨k, hk⟩ : ∃ k, b.val - a.val = k := ⟨b.val - a.val, rfl⟩
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    have ha1 : a.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hab) b.isLt
    let a' : Fin n := ⟨a.val + 1, ha1⟩
    by_cases hasc : π a < π a'
    · exact ⟨a, ha1, le_rfl, hab, hasc, le_rfl⟩
    · have hle : π a' ≤ π a := not_lt.mp hasc
      have hlt_ab : a'.val < b.val := lt_of_le_of_ne (Nat.succ_le_of_lt hab) fun heq ↦
        (hle.trans_lt hπ).ne (congrArg π (Fin.ext heq))
      obtain ⟨t, ht, hta', htb, htasc, htle⟩ :=
        ih (b.val - a'.val) (by dsimp [a']; omega) a' hlt_ab (hle.trans_lt hπ) rfl
      exact ⟨t, ht, by dsimp [a'] at hta'; omega, htb, htasc, htle.trans hle⟩

/-- Zang–Zhou Theorem 2.4 (`\eqref{FSs}`, `mda.tex:2923-2929`): every $d$-Fishburn permutation
avoids $\sigma_d$, for all $d \ge 0$. -/
theorem avoidsSigmaPattern_of_isDFishburn {d n : ℕ} {π : Equiv.Perm (Fin n)}
    (hfish : IsDFishburn d π) : AvoidsSigmaPattern d π := by
  rintro ⟨i, hi, j, u, hij, hasc, hpred, hbet, hmono, hlt⟩
  have hact : IsDActive d π (π i) := (mem_dActiveSet_iff d).mp
    ((isDFishburn_iff d).mp hfish (mem_ascentBottomValues_iff.mpr ⟨i, hi, rfl, hasc⟩))
  have hpos : 0 < (π i : ℕ) := by omega
  have hpj : (⟨(π i : ℕ) - 1, (Nat.sub_lt hpos Nat.one_pos).trans (π i).isLt⟩ : Fin n) =
      π j := Fin.ext (by simp; omega)
  have hsymm : π.symm (π i) < π.symm (π j) := by
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact Fin.lt_def.mpr (by omega)
  have hcard_lt : (Finset.univ.filter fun x : Fin n ↦ x.val < (π i : ℕ) - 1 ∧
      π.symm (π i) < π.symm x ∧ π.symm x < π.symm (π j) ∧ IsDActive d π x).card < d := by
    have hnot := (isDActive_iff_of_pos d π hpos).mp hact; push Not at hnot
    simpa only [hpj] using hnot (hpj ▸ hsymm)
  let b : Fin d → Fin n := fun r ↦ if hr : r.val + 1 < d then u ⟨r.val + 1, hr⟩ else j
  have hstep : ∀ r : Fin d, ∃ (t : Fin n) (ht : t.val + 1 < n),
      (u r).val ≤ t.val ∧ t.val < (b r).val ∧ π t < π ⟨t.val + 1, ht⟩ ∧ π t ≤ π (u r) := fun r ↦
    exists_ascent_le_of_lt π (u r) (b r)
      (by dsimp [b]; split_ifs with hr
          exacts [u.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self _)), (hbet r).2])
      (by dsimp [b]; split_ifs with hr
          exacts [hmono (Fin.lt_def.mpr (Nat.lt_succ_self _)), hlt r])
  choose t ht ht_ge ht_lt ht_asc ht_le using hstep
  have ht_sm : StrictMono t := fun r₁ r₂ hr ↦ by
    have hr1 : r₁.val + 1 < d := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hr) r₂.isLt
    have hb1 : b r₁ = u ⟨r₁.val + 1, hr1⟩ := dite_eq_left hr1
    exact Fin.lt_def.mpr (lt_of_lt_of_le (ht_lt r₁)
      (hb1 ▸ le_trans (u.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hr))) (ht_ge r₂)))
  let S : Finset (Fin n) := Finset.univ.image (fun r : Fin d ↦ π (t r))
  have hS_card : S.card = d := by
    rw [← Finset.card_fin d]
    exact Finset.card_image_of_injective _ (π.injective.comp ht_sm.injective)
  have hS_sub : S ⊆ Finset.univ.filter fun x : Fin n ↦ x.val < (π i : ℕ) - 1 ∧
      π.symm (π i) < π.symm x ∧ π.symm x < π.symm (π j) ∧ IsDActive d π x := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    have hbj : (b r).val ≤ j.val := by
      dsimp [b]; split_ifs with hr; exacts [(hbet ⟨r.val + 1, hr⟩).2.le, le_rfl]
    have hact_t : IsDActive d π (π (t r)) := (mem_dActiveSet_iff d).mp
      ((isDFishburn_iff d).mp hfish (mem_ascentBottomValues_iff.mpr ⟨t r, ht r, rfl, ht_asc r⟩))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by have := lt_of_le_of_lt (ht_le r) (hlt r); omega, ?_, ?_, hact_t⟩
    · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact Fin.lt_def.mpr (by have := (hbet r).1; have := ht_ge r; omega)
    · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact Fin.lt_def.mpr (lt_of_lt_of_le (ht_lt r) hbj)
  exact absurd (hS_card.ge.trans (Finset.card_le_card hS_sub)) hcard_lt.not_ge

/-- Equality $\mathcal{F}_d = \mathfrak{S}(\sigma_d)$ holds for $d \le 1$ (`mda.tex:2928-2929`).
-/
theorem isDFishburn_iff_avoidsSigmaPattern_of_le_one {d n : ℕ} (hd : d ≤ 1)
    (π : Equiv.Perm (Fin n)) : IsDFishburn d π ↔ AvoidsSigmaPattern d π := by
  refine ⟨avoidsSigmaPattern_of_isDFishburn, fun hav ↦ ?_⟩
  rw [isDFishburn_iff_avoidsDFishburnPattern, containsDFishburnPattern_def]
  rintro ⟨i, hi, j, hij, hasc, hpred, hna⟩; apply hav
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · exact ⟨i, hi, j, OrderEmbedding.ofStrictMono Fin.elim0 (fun a ↦ Fin.elim0 a),
      hij, hasc, hpred, fun r ↦ r.elim0, fun a ↦ a.elim0, fun r ↦ r.elim0⟩
  · have hpos : 0 < (π i : ℕ) := by omega
    have hnot := (isDActive_iff_of_pos 1 π hpos).not.mp hna; push Not at hnot
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hnot.2)
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx_lt, hix, hxj, _⟩
    have hx_lt_j : x < π j := Fin.lt_def.mpr (by omega)
    have hix' : i < π.symm x := by simpa only [Equiv.symm_apply_apply] using hix
    have hpj : (⟨(π i : ℕ) - 1, (Nat.sub_lt hpos Nat.one_pos).trans (π i).isLt⟩ : Fin n) =
        π j := Fin.ext (by simp; omega)
    have hxj' : π.symm x < j := by simpa only [hpj, Equiv.symm_apply_apply] using hxj
    have hne : π.symm x ≠ ⟨i.val + 1, hi⟩ := fun heq ↦ by
      have h1 : x = π ⟨i.val + 1, hi⟩ := by
        simpa only [heq] using (Equiv.apply_symm_apply π x).symm
      exact (hx_lt_j.trans (Fin.lt_def.mpr (by omega))).trans hasc |>.ne h1
    let u : Fin 1 ↪o Fin n := OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ π.symm x)
      (fun a b h ↦ absurd (Subsingleton.elim a b ▸ h) (lt_irrefl _))
    refine ⟨i, hi, j, u, hij, hasc, hpred,
      fun _ ↦ ⟨lt_of_le_of_ne (Nat.succ_le_of_lt hix') fun h ↦ hne (Fin.ext h.symm), hxj'⟩,
      fun a b h ↦ absurd (Subsingleton.elim a b ▸ h) (lt_irrefl _),
      fun _ ↦ by change π (π.symm x) < π j; rw [Equiv.apply_symm_apply]; exact hx_lt_j⟩

/-- Proposition (`mda.tex:2931-2950`): $\mathcal{F}_d(213) = \mathfrak{S}(\sigma_d, 213)$ for
every $d \ge 0$. -/
theorem isDFishburn_and_avoids213_iff (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (IsDFishburn d π ∧ π.AvoidsPattern PatternPerm.perm213) ↔
      (AvoidsSigmaPattern d π ∧ π.AvoidsPattern PatternPerm.perm213) := by
  refine ⟨fun ⟨hf, h213⟩ ↦ ⟨avoidsSigmaPattern_of_isDFishburn hf, h213⟩, fun ⟨hav, h213⟩ ↦ ?_⟩
  refine ⟨?_, h213⟩
  rw [isDFishburn_iff_avoidsDFishburnPattern, containsDFishburnPattern_def]
  rintro ⟨i, hi, j, hij, hasc, hpred, hna⟩; apply hav
  have hpos : 0 < (π i : ℕ) := by omega
  have hnot := (isDActive_iff_of_pos d π hpos).not.mp hna; push Not at hnot
  let S := Finset.univ.filter fun x : Fin n ↦ x.val < (π i : ℕ) - 1 ∧
    π.symm (π i) < π.symm x ∧
    π.symm x < π.symm ⟨(π i : ℕ) - 1, (Nat.sub_lt hpos Nat.one_pos).trans (π i).isLt⟩ ∧
    IsDActive d π x
  have hP_card : d ≤ (S.image π.symm).card := by
    rw [Finset.card_image_of_injective S π.symm.injective]; exact hnot.2
  obtain ⟨Q, hQP, hQ_card⟩ := Finset.exists_subset_card_eq hP_card
  let u : Fin d ↪o Fin n := Q.orderEmbOfFin hQ_card
  have hu_mem : ∀ r : Fin d, π (u r) ∈ S := fun r ↦ by
    rcases Finset.mem_image.mp (hQP (Finset.orderEmbOfFin_mem Q hQ_card r)) with ⟨x, _, hux⟩
    rwa [← hux, Equiv.apply_symm_apply]
  have hpj : (⟨(π i : ℕ) - 1, (Nat.sub_lt hpos Nat.one_pos).trans (π i).isLt⟩ : Fin n) =
      π j := Fin.ext (by simp; omega)
  have hu_lt_j : ∀ r : Fin d, u r < j := fun r ↦ by
    simpa only [Equiv.symm_apply_apply, hpj] using (Finset.mem_filter.mp (hu_mem r)).2.2.2.1
  have hu_val_lt : ∀ r : Fin d, π (u r) < π j := fun r ↦
    Fin.lt_def.mpr (by have := (Finset.mem_filter.mp (hu_mem r)).2.1; omega)
  have hu_bet : ∀ r : Fin d, i.val + 1 < (u r).val ∧ (u r).val < j.val := fun r ↦ by
    have hi_lt : i < u r := by
      simpa only [Equiv.symm_apply_apply] using (Finset.mem_filter.mp (hu_mem r)).2.2.1
    have hne : u r ≠ ⟨i.val + 1, hi⟩ := fun heq ↦
      ((hu_val_lt r).trans (Fin.lt_def.mpr (by omega)) |>.trans hasc).ne (congrArg π heq)
    exact ⟨lt_of_le_of_ne (Nat.succ_le_of_lt hi_lt) (fun h ↦ hne (Fin.ext h.symm)), hu_lt_j r⟩
  have hu_sm : StrictMono (fun r ↦ π (u r)) := fun r₁ r₂ hr ↦ by
    by_contra hge
    have hlt21 : π (u r₂) < π (u r₁) := lt_of_le_of_ne (not_lt.mp hge)
      fun heq ↦ (u.strictMono hr).ne (π.injective heq.symm)
    exact (Equiv.Perm.avoidsPattern_perm213_iff π).mp h213
      (u r₁) (u r₂) j (u.strictMono hr) (hu_lt_j r₂) ⟨hlt21, hu_val_lt r₁⟩
  exact ⟨i, hi, j, u, hij, hasc, hpred, hu_bet, hu_sm, hu_val_lt⟩

/-! ### Prefix-factor lemmas (Lemmas 8.2–8.3) and $\mathcal{F}_{d, n}(213)$ bijection -/

private lemma replicate_U_prefix_le_semilength {k : ℕ} {ρ : DyckWord}
    (h : List.replicate k DyckStep.U <+: ρ.toList) : k ≤ ρ.semilength := by
  rcases h with ⟨t, ht⟩
  have hc := congrArg (List.count DyckStep.U) ht
  simp only [List.count_append, List.count_replicate, beq_self_eq_true, ite_true] at hc
  rw [DyckWord.semilength, ← hc]; exact Nat.le_add_right k _

/-- Lemma `\label{incr_prefix}` (`mda.tex:2978-2987`): for $\pi \in \mathfrak{S}_n(213)$ and
$\rho = \phi(\pi)$, the first $k$ entries of $\pi$ are increasing if and only if $\mathrm{U}^k$ is
a prefix of $\rho$. -/
theorem incr_prefix {n k : ℕ} (hk : k ≤ n) (π : Equiv.Perm (Fin n))
    (hπ : π.AvoidsPattern PatternPerm.perm213) :
    StrictMono (fun r : Fin k ↦ π ⟨r.val, r.isLt.trans_le hk⟩) ↔
      List.replicate k DyckStep.U <+: (phiEquiv n ⟨π, hπ⟩).1.toList := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact iff_of_true (fun a ↦ a.elim0) List.nil_prefix
    · rcases n with _ | m; · omega
      rw [phiEquiv_succ]
      let v := (π 0).val; let ℓ := m - v
      let wL := (phiEquiv ℓ ⟨headLeftPerm π hπ, headLeftPerm_avoids π hπ⟩).1
      let wR := (phiEquiv v ⟨headRightPerm π hπ, headRightPerm_avoids π hπ⟩).1
      have hlist : (wL.nest + wR).toList =
          DyckStep.U :: (wL.toList ++ DyckStep.D :: wR.toList) := by
        change [DyckStep.U] ++ wL.toList ++ [DyckStep.D] ++ wR.toList = _
        simp [List.append_assoc]
      rw [hlist]
      rcases k with _ | k'; · exact absurd hk0 (Nat.lt_irrefl 0)
      rw [List.replicate_succ, List.cons_prefix_cons]
      rcases Nat.eq_zero_or_pos k' with rfl | hk'0
      · simp only [List.replicate_zero, List.nil_prefix, and_true, iff_true]
        intro a b h; omega
      · have hpref : List.replicate k' DyckStep.U <+: wL.toList ++ DyckStep.D :: wR.toList ↔
            k' ≤ ℓ ∧ List.replicate k' DyckStep.U <+: wL.toList := by
          refine ⟨fun ⟨t, ht⟩ ↦ ?_,
            fun ⟨_, ⟨t, ht⟩⟩ ↦ ⟨t ++ DyckStep.D :: wR.toList, by rw [← List.append_assoc, ht]⟩⟩
          have hlen_le : k' ≤ wL.toList.length := by
            by_contra hgt; have hlt : wL.toList.length < k' := not_le.mp hgt
            have h1 := congrArg (fun l : List DyckStep ↦ l[wL.toList.length]?) ht
            rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate,
              ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), List.getElem?_append_right (le_refl _),
              Nat.sub_self] at h1; simp at h1
          have hLpref : List.replicate k' DyckStep.U <+: wL.toList := by
            have ht' := congrArg (List.take k') ht
            rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
              List.take_append_of_le_length hlen_le] at ht'
            exact ht' ▸ List.take_prefix k' wL.toList
          have hkℓ := replicate_U_prefix_le_semilength hLpref
          rw [(phiEquiv ℓ ⟨headLeftPerm π hπ, headLeftPerm_avoids π hπ⟩).2] at hkℓ
          exact ⟨hkℓ, hLpref⟩
        rw [hpref]; refine ⟨fun hsm ↦ ⟨rfl, ?_⟩, fun ⟨_, hkℓ, hL⟩ ↦ ?_⟩
        · have hkℓ : k' ≤ ℓ := by
            by_contra hgt
            exact (hsm (a := ⟨0, Nat.succ_pos k'⟩) (b := ⟨k', Nat.lt_succ_self k'⟩)
              (Fin.lt_def.mpr hk'0)).asymm (lt_head_of_sub_lt hπ (q := ⟨k', by omega⟩)
              (not_le.mp hgt))
          refine ⟨hkℓ, (ih ℓ (Nat.lt_succ_of_le (Nat.sub_le m v)) hkℓ
            (headLeftPerm π hπ) (headLeftPerm_avoids π hπ)).mp fun a b hab ↦ ?_⟩
          dsimp only; rw [headLeftPerm_lt_iff]
          exact hsm (a := ⟨a.val + 1, by omega⟩) (b := ⟨b.val + 1, by omega⟩)
            (Fin.lt_def.mpr (Nat.succ_lt_succ hab))
        · have hsmL := (ih ℓ (Nat.lt_succ_of_le (Nat.sub_le m v)) hkℓ
            (headLeftPerm π hπ) (headLeftPerm_avoids π hπ)).mpr hL
          intro a b hab; dsimp only
          rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
          · rw [show (⟨a.val, a.isLt.trans_le hk⟩ : Fin (m + 1)) = 0 from Fin.ext ha0]
            exact head_lt_of_le_sub hπ (lt_of_le_of_lt (Nat.zero_le _) hab)
              (Nat.le_trans (Nat.lt_succ_iff.mp b.isLt) hkℓ)
          · have hlt' := hsmL (a := ⟨a.val - 1, by omega⟩) (b := ⟨b.val - 1, by omega⟩)
              (Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega))
            dsimp only at hlt'; rw [headLeftPerm_lt_iff] at hlt'
            simpa only [show a.val - 1 + 1 = a.val by omega,
              show b.val - 1 + 1 = b.val by omega] using hlt'

private lemma dduFactor_infix_nest_add_iff (d : ℕ) (wL wR : DyckWord) :
    dduFactor d <:+: (wL.nest + wR).toList ↔
      dduFactor d <:+: wL.toList ∨ dduFactor d <:+: wR.toList ∨
        (wL ≠ 0 ∧ List.replicate (d + 1) DyckStep.U <+: wR.toList) := by
  have hlist : (wL.nest + wR).toList = DyckStep.U :: (wL.toList ++ DyckStep.D :: wR.toList) := by
    change [DyckStep.U] ++ wL.toList ++ [DyckStep.D] ++ wR.toList = _; simp [List.append_assoc]
  rw [hlist]; constructor
  · rintro ⟨s, t, hst⟩
    have hdrop_R : (wL.toList ++ DyckStep.D :: wR.toList).drop (wL.toList.length + 1) =
        wR.toList := by
      rw [List.drop_append, List.drop_of_length_le (Nat.le_succ _), List.nil_append,
        Nat.add_sub_cancel_left, List.drop_one, List.tail_cons]
    rcases s with _ | ⟨s0, s'⟩
    · rw [dduFactor_def] at hst; simp at hst
    · simp only [List.cons_append, List.cons.injEq, List.append_assoc] at hst
      rcases hst with ⟨rfl, hst'⟩
      by_cases hleft : s'.length + (d + 3) ≤ wL.toList.length
      · refine Or.inl ⟨s', List.take (wL.toList.length - (s'.length + (d + 3))) t, ?_⟩
        have ht := congrArg (List.take wL.toList.length) hst'
        rw [List.take_left, ← List.append_assoc, List.take_append,
          List.take_of_length_le (by simp [length_dduFactor, hleft]),
          List.length_append, length_dduFactor] at ht
        simpa only [List.append_assoc] using ht
      · by_cases hright : wL.toList.length + 1 ≤ s'.length
        · refine Or.inr (Or.inl ⟨s'.drop (wL.toList.length + 1), t, ?_⟩)
          have hdrop := congrArg (List.drop (wL.toList.length + 1)) hst'
          rw [hdrop_R, List.drop_append,
            show wL.toList.length + 1 - s'.length = 0 by omega, List.drop_zero] at hdrop
          simpa [List.append_assoc] using hdrop
        · have hs_le : s'.length ≤ wL.toList.length := by omega
          let k := wL.toList.length - s'.length
          have hk_lt : k < d + 3 := by omega
          have helem := congrArg (fun l : List DyckStep ↦ l[wL.toList.length]?) hst'
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_append_right hs_le,
            List.getElem?_append_left (by simp only [length_dduFactor]; exact hk_lt)] at helem
          rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
          · have hsw : s'.length = wL.toList.length := by omega
            have hdrop := congrArg (List.drop (wL.toList.length + 1)) hst'
            rw [hdrop_R, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
              hsw, Nat.add_sub_cancel_left,
              List.drop_append_of_le_length (by simp [length_dduFactor]), dduFactor_def,
              List.drop_one, List.tail_cons, List.cons_append] at hdrop
            rcases hwR : wR.toList with _ | ⟨a, as⟩
            · have hl := congrArg List.length hdrop; simp [hwR] at hl
            · have hhead := DyckWord.head_eq_U wR (by simp [hwR])
              rw [hwR] at hdrop
              have ha : a = DyckStep.D := (List.cons.inj hdrop).1.symm
              simp only [hwR, List.head_cons] at hhead
              exact absurd (ha.symm.trans hhead) (by decide)
          · have hneL : wL ≠ 0 := fun h0 ↦ by
              have : wL.toList.length = 0 := by rw [h0]; rfl
              dsimp [k] at hk1; omega
            refine Or.inr (Or.inr ⟨hneL, t, ?_⟩)
            have hdrop := congrArg (List.drop (wL.toList.length + 1)) hst'
            rwa [hdrop_R, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
              show wL.toList.length + 1 - s'.length = 2 by dsimp [k] at hk1; omega,
              List.drop_append_of_le_length (by simp [length_dduFactor]), dduFactor_def,
              List.drop_succ_cons, List.drop_succ_cons, List.drop_zero] at hdrop
          · have hm : wL.toList.length - s'.length = (k - 2) + 2 := by dsimp [k] at hk2 ⊢; omega
            have hm' : k - 2 < d + 1 := by omega
            rw [dduFactor_def, hm, List.getElem?_cons_succ, List.getElem?_cons_succ,
              List.getElem?_replicate] at helem
            simp [hm'] at helem
  · rintro (⟨s, t, hst⟩ | ⟨s, t, hst⟩ | ⟨hneL, t, ht⟩)
    · exact ⟨DyckStep.U :: s, t ++ DyckStep.D :: wR.toList, by simp [← List.append_assoc, hst]⟩
    · refine ⟨DyckStep.U :: (wL.toList ++ [DyckStep.D] ++ s), t, ?_⟩
      rw [← hst]; simp [List.append_assoc]
    · have hlast : wL.toList = wL.toList.dropLast ++ [DyckStep.D] := by
        have h := DyckWord.getLast_eq_D wL (DyckWord.toList_ne_nil.mpr hneL)
        nth_rw 1 [← wL.toList.dropLast_append_getLast (DyckWord.toList_ne_nil.mpr hneL), h]
      refine ⟨DyckStep.U :: wL.toList.dropLast, t, ?_⟩
      rw [← ht]; conv_rhs => rw [hlast]
      rw [dduFactor_def]; simp [List.append_assoc]

private lemma containsSigmaPattern_of_slice {d n k : ℕ} {π : Equiv.Perm (Fin n)}
    {ρ : Equiv.Perm (Fin k)} (a : ℕ) (hak : a + k ≤ n)
    (hord : ∀ x y : Fin k, π ⟨a + x.val, by omega⟩ < π ⟨a + y.val, by omega⟩ ↔ ρ x < ρ y)
    (hpr : ∀ x y : Fin k, (π ⟨a + x.val, by omega⟩ : ℕ) + 1 = (π ⟨a + y.val, by omega⟩ : ℕ) →
      (ρ x : ℕ) + 1 = (ρ y : ℕ))
    {i : Fin n} {hi : i.val + 1 < n} {j : Fin n} {u : Fin d ↪o Fin n}
    (ha : a ≤ i.val) (hb : j.val < a + k) (hij : i.val + 1 < j.val)
    (hasc : π i < π ⟨i.val + 1, hi⟩) (hp : (π j : ℕ) + 1 = (π i : ℕ))
    (hbet : ∀ r : Fin d, i.val + 1 < (u r).val ∧ (u r).val < j.val)
    (hmono : StrictMono (fun r ↦ π (u r))) (hlt : ∀ r : Fin d, π (u r) < π j) :
    ContainsSigmaPattern d ρ := by
  let i' : Fin k := ⟨i.val - a, by omega⟩
  have hi' : i'.val + 1 < k := by dsimp [i']; omega
  let j' : Fin k := ⟨j.val - a, by omega⟩
  let u' : Fin d ↪o Fin k := OrderEmbedding.ofStrictMono
    (fun r ↦ ⟨(u r).val - a, by have := (hbet r).2; omega⟩)
    (fun r₁ r₂ hr ↦ Fin.lt_def.mpr (by
      have := (hbet r₁).1; have := (hbet r₂).1; have := u.strictMono hr; dsimp; omega))
  have hu' : ∀ r : Fin d, (u' r).val = (u r).val - a := fun _ ↦ rfl
  have hi_eq : (⟨a + i'.val, by dsimp [i']; omega⟩ : Fin n) = i := Fin.ext (by dsimp [i']; omega)
  have hi1_eq : (⟨a + (⟨i'.val + 1, hi'⟩ : Fin k).val, by dsimp [i']; omega⟩ : Fin n) =
      ⟨i.val + 1, hi⟩ := Fin.ext (by dsimp [i']; omega)
  have hj_eq : (⟨a + j'.val, by dsimp [j']; omega⟩ : Fin n) = j := Fin.ext (by dsimp [j']; omega)
  have hu_eq : ∀ r : Fin d, (⟨a + (u' r).val, by have := (u' r).isLt; omega⟩ : Fin n) = u r :=
    fun r ↦ Fin.ext (by have := hu' r; have := (hbet r).1; dsimp; omega)
  refine ⟨i', hi', j', u', by dsimp [i', j']; omega,
    (hord _ _).mp (by rwa [hi_eq, hi1_eq]), hpr _ _ (by rwa [hj_eq, hi_eq]),
    fun r ↦ ⟨by have := (hbet r).1; have := hu' r; dsimp [i']; omega,
      by have := (hbet r).2; have := hu' r; dsimp [j']; omega⟩,
    fun r₁ r₂ hr ↦ (hord _ _).mp (by rw [hu_eq, hu_eq]; exact hmono hr),
    fun r ↦ (hord _ _).mp (by rw [hu_eq, hj_eq]; exact hlt r)⟩

private lemma containsSigmaPattern_of_lift {d n k : ℕ} {π : Equiv.Perm (Fin n)}
    {ρ : Equiv.Perm (Fin k)} (a : ℕ) (hak : a + k ≤ n)
    (hord : ∀ x y : Fin k, ρ x < ρ y ↔ π ⟨a + x.val, by omega⟩ < π ⟨a + y.val, by omega⟩)
    (hpr : ∀ x y : Fin k, (ρ x : ℕ) + 1 = (ρ y : ℕ) →
      (π ⟨a + x.val, by omega⟩ : ℕ) + 1 = (π ⟨a + y.val, by omega⟩ : ℕ)) :
    ContainsSigmaPattern d ρ → ContainsSigmaPattern d π := by
  rintro ⟨i, hi, j, u, hij, hasc, hp, hbet, hmono, hlt⟩
  let u' : Fin d ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun r ↦ ⟨a + (u r).val, by have := (u r).isLt; omega⟩)
    (fun r₁ r₂ hr ↦ Fin.lt_def.mpr (by dsimp; exact Nat.add_lt_add_left (u.strictMono hr) _))
  have hu' : ∀ r : Fin d, (u' r).val = a + (u r).val := fun _ ↦ rfl
  refine ⟨⟨a + i.val, by omega⟩,
    by dsimp only; have := j.isLt; have : i.val + 1 < j.val := hij; omega,
    ⟨a + j.val, by omega⟩, u',
    by dsimp only; have : i.val + 1 < j.val := hij; omega, ?_, hpr _ _ hp,
    fun r ↦ ⟨by have := (hbet r).1; rw [hu']; dsimp; omega,
      by have := (hbet r).2; rw [hu']; dsimp; omega⟩,
    fun r₁ r₂ hr ↦ (hord _ _).mp (hmono hr), fun r ↦ (hord _ _).mp (hlt r)⟩
  change π ⟨a + i.val, _⟩ < π ⟨a + (⟨i.val + 1, hi⟩ : Fin k).val, _⟩
  exact (hord _ _).mp hasc

/-- Lemma `\label{sigma_iff_factor}` (`mda.tex:2989-2997`): for $\pi \in \mathfrak{S}_n(213)$
and $\rho = \phi(\pi)$, $\pi$ contains $\sigma_d$ iff $\mathrm{D}\mathrm{D}\mathrm{U}^{d+1}$ is
a contiguous factor of $\rho$. -/
theorem sigma_iff_factor (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (hπ : π.AvoidsPattern PatternPerm.perm213) :
    ContainsSigmaPattern d π ↔ dduFactor d <:+: (phiEquiv n ⟨π, hπ⟩).1.toList := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · refine iff_of_false (fun ⟨i, _⟩ ↦ i.elim0) (fun ⟨s, t, hst⟩ ↦ ?_)
      have hlen := congrArg List.length hst
      rw [phiEquiv_zero] at hlen; simp only [List.length_append, length_dduFactor] at hlen
      have h0 : (0 : DyckWord).toList.length = 0 := rfl; omega
    · rw [phiEquiv_succ, dduFactor_infix_nest_add_iff]
      let v := (π 0).val; let ℓ := m - v
      let L := headLeftPerm π hπ; let R := headRightPerm π hπ
      have hL_av := headLeftPerm_avoids π hπ; have hR_av := headRightPerm_avoids π hπ
      have hℓ : ℓ < m + 1 := Nat.lt_succ_of_le (Nat.sub_le m v); have hv : v < m + 1 := (π 0).isLt
      rw [← ih ℓ hℓ L hL_av, ← ih v hv R hR_av]
      have hneL_iff : (phiEquiv ℓ ⟨L, hL_av⟩).1 ≠ 0 ↔ 0 < ℓ := by
        refine ⟨fun hne ↦ by_contra fun h0 ↦ hne (DyckWord.ext ?_), fun h0 heq ↦ ?_⟩
        · exact List.length_eq_zero_iff.mp (by rw [← DyckWord.two_mul_semilength_eq_length,
            (phiEquiv ℓ ⟨L, hL_av⟩).2, Nat.eq_zero_of_not_pos h0])
        · have hsem := (phiEquiv ℓ ⟨L, hL_av⟩).2; rw [heq, DyckWord.semilength_zero] at hsem; omega
      have hU_iff : List.replicate (d + 1) DyckStep.U <+: (phiEquiv v ⟨R, hR_av⟩).1.toList ↔
          ∃ hdv : d + 1 ≤ v,
            StrictMono (fun r : Fin (d + 1) ↦ R ⟨r.val, r.isLt.trans_le hdv⟩) := by
        refine ⟨fun hU ↦ ?_, fun ⟨hdv, hsm⟩ ↦ (incr_prefix hdv R hR_av).mp hsm⟩
        have hdv : d + 1 ≤ v := by
          have := replicate_U_prefix_le_semilength hU; rwa [(phiEquiv v ⟨R, hR_av⟩).2] at this
        exact ⟨hdv, (incr_prefix hdv R hR_av).mpr hU⟩
      rw [hneL_iff, hU_iff]
      have h1x : ∀ x : Fin ℓ,
          (⟨1 + x.val, by omega⟩ : Fin (m + 1)) = ⟨x.val + 1, by omega⟩ :=
        fun x ↦ Fin.ext (Nat.add_comm 1 x.val)
      have hL_ord : ∀ x y : Fin ℓ,
          π ⟨1 + x.val, by omega⟩ < π ⟨1 + y.val, by omega⟩ ↔ L x < L y := fun x y ↦ by
        rw [h1x x, h1x y]; exact (headLeftPerm_lt_iff π hπ x y).symm
      have hL_pr : ∀ x y : Fin ℓ, (π ⟨1 + x.val, by omega⟩ : ℕ) + 1 =
          (π ⟨1 + y.val, by omega⟩ : ℕ) → (L x : ℕ) + 1 = (L y : ℕ) := fun x y h ↦ by
        rw [h1x x, h1x y] at h; exact (headLeftPerm_pred_iff π hπ x y).mpr h
      have hL_pr' : ∀ x y : Fin ℓ, (L x : ℕ) + 1 = (L y : ℕ) →
          (π ⟨1 + x.val, by omega⟩ : ℕ) + 1 = (π ⟨1 + y.val, by omega⟩ : ℕ) := fun x y h ↦ by
        rw [h1x x, h1x y]; exact (headLeftPerm_pred_iff π hπ x y).mp h
      have hR_ord : ∀ x y : Fin v, π ⟨ℓ + 1 + x.val, by have := x.isLt; omega⟩ <
          π ⟨ℓ + 1 + y.val, by have := y.isLt; omega⟩ ↔ R x < R y := fun x y ↦ by
        dsimp only [ℓ, v, R]; rw [Fin.lt_def, Fin.lt_def, val_headRightPerm, val_headRightPerm]
      have hR_pr : ∀ x y : Fin v, (π ⟨ℓ + 1 + x.val, by have := x.isLt; omega⟩ : ℕ) + 1 =
          (π ⟨ℓ + 1 + y.val, by have := y.isLt; omega⟩ : ℕ) → (R x : ℕ) + 1 = (R y : ℕ) :=
        fun _ _ h ↦ by
          dsimp only [ℓ, v, R] at h ⊢; rw [val_headRightPerm, val_headRightPerm]; exact h
      constructor
      · rintro ⟨i, hi, j, u, hij, hasc, hpred, hbet, hmono, hlt⟩
        by_cases hjL : j.val ≤ ℓ
        · have hi0 : 0 < i.val := by
            by_contra h0
            have hjgt := head_lt_of_le_sub hπ (by omega) hjL
            have : (π i).val = v := by rw [show i = 0 from Fin.ext (Nat.eq_zero_of_not_pos h0)]
            change v < (π j).val at hjgt; omega
          exact Or.inl (containsSigmaPattern_of_slice 1 (by omega) hL_ord hL_pr hi0
            (by omega) hij hasc hpred hbet hmono hlt)
        · have hjR : ℓ < j.val := not_le.mp hjL
          by_cases hiR : ℓ < i.val
          · exact Or.inr (Or.inl (containsSigmaPattern_of_slice (ℓ + 1) (by omega) hR_ord hR_pr
              hiR (by have := j.isLt; omega) hij hasc hpred hbet hmono hlt))
          · have hi0 : i = 0 := by
              by_contra hne0
              have hli := head_lt_of_le_sub hπ (Nat.pos_of_ne_zero fun h ↦ hne0 (Fin.ext h))
                (not_lt.mp hiR)
              have hlj := lt_head_of_sub_lt hπ hjR
              change v < (π i).val at hli; change (π j).val < v at hlj; omega
            have hℓpos : 0 < ℓ := by
              by_contra hℓ0; dsimp [ℓ, v] at hℓ0
              have h1 := lt_head_of_sub_lt hπ (q := ⟨1, by omega⟩) (by dsimp; omega)
              have hasc' : π 0 < π ⟨1, by omega⟩ := by subst hi0; exact hasc
              exact h1.asymm hasc'
            have hpj_val : (π j).val + 1 = v := by subst hi0; exact hpred
            let q : Fin v := ⟨j.val - (ℓ + 1), by have := j.isLt; omega⟩
            have hRq : (R q).val = v - 1 := by
              dsimp only [R]; rw [val_headRightPerm,
                show (⟨m - (π 0).val + 1 + q.val, by have := q.isLt; omega⟩ : Fin (m + 1)) =
                  j from Fin.ext (by dsimp [q, ℓ, v]; omega)]; omega
            have hdv_q : d ≤ q.val := by
              by_cases hd0 : d = 0; · rw [hd0]; exact Nat.zero_le _
              · have hu_ge : ∀ (r : ℕ) (hr : r < d), ℓ + 1 + r ≤ (u ⟨r, hr⟩).val := fun r ↦ by
                  induction r with
                  | zero =>
                    intro hr; by_contra hle
                    have hu_gt := head_lt_of_le_sub hπ (by have := (hbet ⟨0, hr⟩).1; omega)
                      (show (u ⟨0, hr⟩).val ≤ m - (π 0).val by dsimp [ℓ, v] at hle; omega)
                    have h1 : (π (u ⟨0, hr⟩)).val < (π j).val := hlt ⟨0, hr⟩
                    change v < (π (u ⟨0, hr⟩)).val at hu_gt; omega
                  | succ r' ih' =>
                    intro hr
                    have hlt_r := u.strictMono (a := ⟨r', Nat.lt_of_succ_lt hr⟩)
                      (b := ⟨r' + 1, hr⟩) (Fin.lt_def.mpr (Nat.lt_succ_self r'))
                    have := ih' (Nat.lt_of_succ_lt hr); change _ < (u _).val at hlt_r; omega
                have hd_lt := Nat.sub_lt (Nat.pos_of_ne_zero hd0) Nat.one_pos
                have := hu_ge (d - 1) hd_lt; have := (hbet ⟨d - 1, hd_lt⟩).2; dsimp [q]; omega
            have hdv : d + 1 ≤ v := lt_of_le_of_lt hdv_q q.isLt
            refine Or.inr (Or.inr ⟨hℓpos, hdv, fun a b hab ↦ ?_⟩)
            have ha_lt_q : a.val < q.val := by have : a.val < b.val := hab; omega
            have hne_q : ∀ c : Fin (d + 1), c.val < q.val →
                (R ⟨c.val, c.isLt.trans_le hdv⟩).val < v - 1 := fun c hc ↦ by
              have hne : (⟨c.val, c.isLt.trans_le hdv⟩ : Fin v) ≠ q :=
                fun heq ↦ hc.ne (congrArg Fin.val heq)
              have hne_v : (R ⟨c.val, c.isLt.trans_le hdv⟩).val ≠ v - 1 :=
                fun heq ↦ hne (R.injective (Fin.ext (heq.trans hRq.symm)))
              have := (R ⟨c.val, c.isLt.trans_le hdv⟩).isLt; omega
            rcases eq_or_lt_of_le (show b.val ≤ q.val by have := b.isLt; omega) with hbq | hbq_lt
            · dsimp only; rw [show (⟨b.val, b.isLt.trans_le hdv⟩ : Fin v) = q from Fin.ext hbq,
                Fin.lt_def, hRq]
              exact hne_q a ha_lt_q
            · by_contra hge
              have hba : R ⟨b.val, b.isLt.trans_le hdv⟩ < R ⟨a.val, a.isLt.trans_le hdv⟩ :=
                lt_of_le_of_ne (not_lt.mp hge) fun heq ↦
                  hab.ne (Fin.ext (by simpa using congrArg Fin.val (R.injective heq.symm)))
              exact (Equiv.Perm.avoidsPattern_perm213_iff R).mp hR_av
                ⟨a.val, a.isLt.trans_le hdv⟩ ⟨b.val, b.isLt.trans_le hdv⟩ q
                (Fin.lt_def.mpr hab) (Fin.lt_def.mpr hbq_lt)
                ⟨hba, Fin.lt_def.mpr (by rw [hRq]; exact hne_q a ha_lt_q)⟩
      · rintro (hL | hR | ⟨hℓpos, hdv, hsm⟩)
        · exact containsSigmaPattern_of_lift 1 (by omega) (fun x y ↦ (hL_ord x y).symm) hL_pr' hL
        · exact containsSigmaPattern_of_lift (ℓ + 1) (by omega) (fun x y ↦ (hR_ord x y).symm)
            (fun x y h ↦ by dsimp only [ℓ, v, R] at h ⊢; rw [val_headRightPerm,
              val_headRightPerm] at h; exact h) hR
        · have hvpos : 0 < v := Nat.lt_of_lt_of_le (Nat.succ_pos d) hdv
          let q : Fin v := R.symm ⟨v - 1, Nat.sub_lt hvpos Nat.one_pos⟩
          have hRq : (R q).val = v - 1 := congrArg Fin.val (R.apply_symm_apply _)
          have hd_le_q : d ≤ q.val := by
            by_contra hlt_q; have hq1 : q.val + 1 ≤ d := not_le.mp hlt_q
            have hlt_R := hsm (a := ⟨q.val, by omega⟩) (b := ⟨q.val + 1, by omega⟩)
              (Fin.lt_def.mpr (Nat.lt_succ_self _))
            dsimp only at hlt_R
            rw [show (⟨q.val, by omega⟩ : Fin v) = q from Fin.ext rfl, Fin.lt_def, hRq] at hlt_R
            have hle_R := Nat.le_sub_one_of_lt (R ⟨q.val + 1, by omega⟩).isLt; omega
          let j : Fin (m + 1) := ⟨ℓ + 1 + q.val, by have := q.isLt; omega⟩
          have hπ_at : ∀ x : Fin v,
              (π ⟨ℓ + 1 + x.val, by have := x.isLt; omega⟩).val = (R x).val :=
            fun x ↦ by dsimp only [ℓ, v, R]; rw [val_headRightPerm]
          have hj_val : (π j).val = v - 1 := by simpa [j, hRq] using hπ_at q
          have hm0 : 0 < m := by dsimp only [ℓ, v] at hℓpos; omega
          have h1_val : v < (π ⟨1, by omega⟩).val :=
            head_lt_of_le_sub hπ Nat.zero_lt_one (by dsimp only [ℓ, v] at hℓpos; exact hℓpos)
          let u : Fin d ↪o Fin (m + 1) := OrderEmbedding.ofStrictMono
            (fun r ↦ ⟨ℓ + 1 + r.val, by have := r.isLt; have := q.isLt; omega⟩)
            (fun a b hab ↦ Fin.lt_def.mpr (by dsimp; exact Nat.add_lt_add_left hab _))
          have hu_val : ∀ r : Fin d, u r = ⟨ℓ + 1 + r.val, by omega⟩ := fun _ ↦ rfl
          refine ⟨0, by dsimp; omega, j, u, by change 0 + 1 < ℓ + 1 + q.val; omega,
            Fin.lt_def.mpr h1_val, by change (π j).val + 1 = v; omega,
            fun r ↦ ⟨by have := congrArg Fin.val (hu_val r); dsimp at this
                        change 0 + 1 < (u r).val; omega,
              by rw [hu_val r]; dsimp [j]; exact Nat.add_lt_add_left (r.isLt.trans_le hd_le_q) _⟩,
            fun a b hab ↦ ?_, fun r ↦ ?_⟩
          · dsimp only
            rw [Fin.lt_def, hu_val a, hu_val b,
              hπ_at ⟨a.val, a.isLt.trans_le (Nat.le_of_succ_le hdv)⟩,
              hπ_at ⟨b.val, b.isLt.trans_le (Nat.le_of_succ_le hdv)⟩]
            exact @hsm ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
              (Fin.lt_def.mpr hab)
          · rw [Fin.lt_def, hu_val r, hπ_at ⟨r.val, r.isLt.trans_le (Nat.le_of_succ_le hdv)⟩]
            dsimp only [j]
            rw [hπ_at q, hRq]
            have hne : (⟨r.val, r.isLt.trans_le (Nat.le_of_succ_le hdv)⟩ : Fin v) ≠ q :=
              fun heq ↦ (r.isLt.trans_le hd_le_q).ne (congrArg Fin.val heq)
            have hne_v : (R ⟨r.val, r.isLt.trans_le (Nat.le_of_succ_le hdv)⟩).val ≠ v - 1 :=
              fun heq ↦ hne (R.injective (Fin.ext (heq.trans hRq.symm)))
            have := (R ⟨r.val, r.isLt.trans_le (Nat.le_of_succ_le hdv)⟩).isLt; omega

/-- Bijection between `213`-avoiding $d$-Fishburn permutations of length `n` and
$\mathrm{D}\mathrm{D}\mathrm{U}^{d+1}$-avoiding Dyck words of semilength `n`. -/
def dFishburn213EquivDyckAvoid (d n : ℕ) :
    {π : Equiv.Perm (Fin n) // IsDFishburn d π ∧ π.AvoidsPattern PatternPerm.perm213} ≃
      {ρ : DyckWord // ρ.semilength = n ∧ ¬ dduFactor d <:+: ρ.toList} where
  toFun := fun ⟨π, hf, h213⟩ ↦
    let ρ := phiEquiv n ⟨π, h213⟩
    ⟨ρ.1, ρ.2, fun hinf ↦
      (avoidsSigmaPattern_iff d).mp ((isDFishburn_and_avoids213_iff d π).mp ⟨hf, h213⟩).1
        ((sigma_iff_factor d π h213).mpr hinf)⟩
  invFun := fun ⟨ρ, hlen, hav⟩ ↦
    let π := (phiEquiv n).symm ⟨ρ, hlen⟩
    have hnot : AvoidsSigmaPattern d π.1 := by
      rw [avoidsSigmaPattern_iff, sigma_iff_factor d π.1 π.2]
      rw [Subtype.coe_eta, Equiv.apply_symm_apply]; exact hav
    ⟨π.1, ((isDFishburn_and_avoids213_iff d π.1).mpr ⟨hnot, π.2⟩).1, π.2⟩
  left_inv := fun ⟨π, _, h213⟩ ↦ Subtype.ext <|
    congrArg (fun x : {π : Equiv.Perm (Fin n) // π.AvoidsPattern PatternPerm.perm213} ↦ x.1)
      ((phiEquiv n).left_inv ⟨π, h213⟩)
  right_inv := fun ⟨ρ, hlen, _⟩ ↦ Subtype.ext <|
    congrArg (fun x : {ρ : DyckWord // ρ.semilength = n} ↦ x.1)
      ((phiEquiv n).right_inv ⟨ρ, hlen⟩)

end Papers.arxiv_2406_12610
