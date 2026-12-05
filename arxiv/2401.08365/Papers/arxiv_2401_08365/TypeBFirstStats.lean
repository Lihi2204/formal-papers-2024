module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Combinatorics of
   q,r-analogues of Stirling numbers of type B", arXiv:2401.08365,
   https://arxiv.org/abs/2401.08365, DOI: https://doi.org/10.1016/j.disc.2025.114876. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08365.TypeBFirstRGWords
public import PaperLib.Combinatorics.Derangements.CycleStatistics
import Mathlib.Data.Finset.Sort

/-!
# Flag-Inversion Statistics and One-Line Cycle Concatenation for Type B

This module formalizes the statistics $\mathrm{inv}_B$, $\mathrm{neg}$, and
$\mathrm{finv} = 2\,\mathrm{inv}_B + \mathrm{neg}$ on type $B$ restricted growth words of the first
kind, their one-line cycle-concatenation interpretation via $\tau \in B_n$, and the explicit
nine-element verification examples for Eli Bagno and David Garber, *Combinatorics of
$q,r$-analogues of Stirling numbers of type $B$* (`arXiv:2401.08365`).

## Main declarations

- `Papers.arxiv_2401_08365.invB`, `Papers.arxiv_2401_08365.negStat`,
  `Papers.arxiv_2401_08365.finv`: inversion, negative-location, and flag-inversion statistics on
  `Fin n → ℤ × ℤ`.
- `Papers.arxiv_2401_08365.tauOfSignedPerm`,
  `Papers.arxiv_2401_08365.negStat_phiB_eq_card_isNegative_tau`,
  `Papers.arxiv_2401_08365.invB_phiB_eq_inversionCount_tau`: the one-line signed permutation
  $\tau$ obtained from the first halves of standard cycles and its correspondence with
  $\mathrm{neg}$ and $\mathrm{inv}_B$.
- `Papers.arxiv_2401_08365.examRG1SplitPerm`, `Papers.arxiv_2401_08365.examRG1NonSplitPerm`,
  `Papers.arxiv_2401_08365.stats_examRG1NonSplitPerm`: worked examples in $B_9$.

## Source correspondence

- `main.tex`, lines 677–681 and 712–775 (Examples, Definition
  `\label{def finv}`, Examples `\label{example of RG1 word}` and
  `\label{example of a signed permutation}`, and the one-line $\tau$ remark).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08365

open scoped Finset

/-! ### Statistics $\mathrm{inv}_B$, $\mathrm{neg}$, $\mathrm{finv}$ and one-line $\tau$ -/

/-- The type $B$ inversion statistic $\mathrm{inv}_B(\omega)$: the number of index pairs $i < j$
with $\omega_j \prec_{\mathrm{abslex}} \omega_i$. -/
def invB {n : ℕ} (ω : Fin n → ℤ × ℤ) : ℕ :=
  #{p : Fin n × Fin n | p.1 < p.2 ∧ absLexLT (ω p.2) (ω p.1)}

/-- Definitional unfolding of `invB`. -/
theorem invB_def {n : ℕ} (ω : Fin n → ℤ × ℤ) :
    invB ω = #{p : Fin n × Fin n | p.1 < p.2 ∧ absLexLT (ω p.2) (ω p.1)} := by rfl

/-- The negative-location statistic $\mathrm{neg}(\omega) = \#\{t \mid j_t < 0\}$. -/
def negStat {n : ℕ} (ω : Fin n → ℤ × ℤ) : ℕ :=
  #{t : Fin n | (ω t).2 < 0}

/-- Definitional unfolding of `negStat`. -/
theorem negStat_def {n : ℕ} (ω : Fin n → ℤ × ℤ) :
    negStat ω = #{t : Fin n | (ω t).2 < 0} := by rfl

/-- The flag-inversion statistic $\mathrm{finv}(\omega) = 2\,\mathrm{inv}_B(\omega) +
\mathrm{neg}(\omega)$. -/
def finv {n : ℕ} (ω : Fin n → ℤ × ℤ) : ℕ :=
  2 * invB ω + negStat ω

/-- Definitional unfolding of `finv`. -/
theorem finv_def {n : ℕ} (ω : Fin n → ℤ × ℤ) :
    finv ω = 2 * invB ω + negStat ω := by rfl

private def stdCycleMinList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List (Fin n) :=
  let S := Finset.univ.filter (IsCycleMin σ)
  (List.finRange #S).map (S.orderEmbOfFin rfl)

private def stdCycleFirstHalf {n : ℕ} (π : SignedPerm n) (μ : Fin n) : List (pmSet n) :=
  (List.range (unsignedCycleLen π.perm μ)).map
    (fun r ↦ ((signedPermToPmPerm π) ^ r) (posMemPmSet μ))

private def stdCycleFirstHalvesList {n : ℕ} (π : SignedPerm n) : List (pmSet n) :=
  (stdCycleMinList π.perm).flatMap (stdCycleFirstHalf π)

private theorem map_pmAbsFin_stdCycleFirstHalvesList_perm {n : ℕ} (π : SignedPerm n) :
    ((stdCycleFirstHalvesList π).map pmAbsFin).Perm (List.finRange n) := by
  let S := Finset.univ.filter (IsCycleMin π.perm)
  have hmap : (stdCycleFirstHalvesList π).map pmAbsFin =
      (stdCycleMinList π.perm).flatMap
        (fun μ ↦ (List.range (unsignedCycleLen π.perm μ)).map (fun r ↦ (π.perm ^ r) μ)) := by
    simp only [stdCycleFirstHalvesList, List.map_flatMap, stdCycleFirstHalf, List.map_map]
    congr 1; funext μ; congr 1; funext r
    simp [pmAbsFin_pow_signedPermToPmPerm]
  rw [hmap]
  have hnodup_min : (stdCycleMinList π.perm).Nodup :=
    (List.nodup_finRange _).map (S.orderEmbOfFin rfl).injective
  have hnodup : ((stdCycleMinList π.perm).flatMap
      (fun μ ↦ (List.range (unsignedCycleLen π.perm μ)).map (fun r ↦ (π.perm ^ r) μ))).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun μ _ ↦ ?_, hnodup_min.pairwise_of_forall_ne fun μ₁ hμ₁ μ₂ hμ₂ hne ↦ ?_⟩
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb
      exact pow_injOn_range_unsignedCycleLen π.perm μ (List.mem_range.mp ha) (List.mem_range.mp hb)
    · dsimp only [Function.onFun]; rw [List.disjoint_left]
      intro j hj1 hj2
      rcases List.mem_map.mp hj1 with ⟨r₁, _, rfl⟩
      rcases List.mem_map.mp hj2 with ⟨r₂, _, hr₂⟩
      rcases List.mem_map.mp hμ₁ with ⟨u₁, _, rfl⟩
      rcases List.mem_map.mp hμ₂ with ⟨u₂, _, rfl⟩
      have hm1 : IsCycleMin π.perm (S.orderEmbOfFin rfl u₁) :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl u₁)).2
      have hm2 : IsCycleMin π.perm (S.orderEmbOfFin rfl u₂) :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl u₂)).2
      have h1 : π.perm.SameCycle (S.orderEmbOfFin rfl u₁)
          ((π.perm ^ r₁) (S.orderEmbOfFin rfl u₁)) := ⟨(r₁ : ℤ), by simp⟩
      have h2 : π.perm.SameCycle (S.orderEmbOfFin rfl u₂)
          ((π.perm ^ r₁) (S.orderEmbOfFin rfl u₁)) := ⟨(r₂ : ℤ), by rw [zpow_natCast]; exact hr₂⟩
      exact hne (isCycleMin_unique hm1 hm2 (h1.trans h2.symm))
  rw [List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange n)]
  intro i
  simp only [List.mem_finRange, iff_true, List.mem_flatMap, List.mem_map, List.mem_range]
  have hμrange : cycleMinOf π.perm i ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCycleMin_cycleMinOf π.perm i⟩
  rcases hμrange with ⟨u, hu⟩
  exact ⟨cycleMinOf π.perm i, List.mem_map.mpr ⟨u, List.mem_finRange u, hu⟩,
    cycleLoc π.perm (cycleMinOf π.perm i) i, cycleLoc_spec (sameCycle_cycleMinOf π.perm i)⟩

private theorem length_stdCycleFirstHalvesList {n : ℕ} (π : SignedPerm n) :
    (stdCycleFirstHalvesList π).length = n := by
  simpa using (map_pmAbsFin_stdCycleFirstHalvesList_perm π).length_eq

private def tauPerm {n : ℕ} (π : SignedPerm n) : Equiv.Perm (Fin n) :=
  permOfInj
    (fun k ↦ ((stdCycleFirstHalvesList π).map pmAbsFin)[k.val]'(by
      simp [length_stdCycleFirstHalvesList]))
    (fun k₁ k₂ hk ↦ Fin.ext
      (((map_pmAbsFin_stdCycleFirstHalvesList_perm π).nodup_iff.mpr
        (List.nodup_finRange n)).getElem_inj_iff.mp hk))

/-- The signed permutation $\tau \in B_n$ in one-line notation obtained by concatenating the first
halves of the standard cycles of $\pi$ (erasing $-C$ on split cycles and the negated second half on
non-split cycles). -/
def tauOfSignedPerm {n : ℕ} (π : SignedPerm n) : SignedPerm n where
  perm := tauPerm π
  sign := fun k ↦
    decide (((stdCycleFirstHalvesList π)[k.val]'(by
      rw [length_stdCycleFirstHalvesList]; exact k.isLt)).1 < 0)

private theorem tauOfSignedPerm_perm_apply {n : ℕ} (π : SignedPerm n) (k : Fin n) :
    (tauOfSignedPerm π).perm k =
      ((stdCycleFirstHalvesList π).map pmAbsFin)[k.val]'(by
        simp [length_stdCycleFirstHalvesList]) := by
  dsimp only [tauOfSignedPerm, tauPerm]
  exact permOfInj_apply _ _ k

private theorem isNegative_tauOfSignedPerm_iff {n : ℕ} (π : SignedPerm n) (k : Fin n) :
    (tauOfSignedPerm π).IsNegative k ↔ (phiB π ((tauOfSignedPerm π).perm k)).2 < 0 := by
  let x := (stdCycleFirstHalvesList π)[k.val]'(by
    rw [length_stdCycleFirstHalvesList]; exact k.isLt)
  have habs : pmAbsFin x = (tauOfSignedPerm π).perm k := by
    rw [tauOfSignedPerm_perm_apply, List.getElem_map]
  have hxmem : x ∈ stdCycleFirstHalvesList π := List.getElem_mem _
  rcases List.mem_flatMap.mp hxmem with ⟨μ, hμmem, hxhalf⟩
  rcases List.mem_map.mp hμmem with ⟨u, _, rfl⟩
  let S := Finset.univ.filter (IsCycleMin π.perm)
  let μ₀ := S.orderEmbOfFin rfl u
  have hμmin : IsCycleMin π.perm μ₀ :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl u)).2
  rcases List.mem_map.mp hxhalf with ⟨r, hr, hx_eq⟩
  have hrlt : r < unsignedCycleLen π.perm μ₀ := List.mem_range.mp hr
  have hi_eq : (tauOfSignedPerm π).perm k = (π.perm ^ r) μ₀ := by
    rw [← habs, ← hx_eq, pmAbsFin_pow_signedPermToPmPerm, pmAbsFin_posMemPmSet]
  have hμi : cycleMinOf π.perm ((tauOfSignedPerm π).perm k) = μ₀ := by
    rw [hi_eq]; exact cycleMinOf_pow hμmin r
  have hloci : cycleLoc π.perm μ₀ ((tauOfSignedPerm π).perm k) = r := by
    rw [hi_eq]; exact cycleLoc_pow π.perm μ₀ hrlt
  have hneg_k : (tauOfSignedPerm π).IsNegative k ↔ x.1 < 0 := by
    rw [SignedPerm.isNegative_iff]; dsimp only [tauOfSignedPerm]; simp [x]
  let x₀ := ((signedPermToPmPerm π) ^ r) (posMemPmSet μ₀)
  have hxx₀ : x = x₀ := hx_eq.symm
  rw [hneg_k, hxx₀, phiB_apply]
  dsimp only
  rw [hμi, hloci]
  change x₀.1 < 0 ↔ (if 0 < x₀.1 then (1 : ℤ) else -1) * ((r : ℤ) + 1) < 0
  have hnz : x₀.1 ≠ 0 := (mem_pmSet.mp x₀.2).1
  by_cases hp : 0 < x₀.1
  · rw [ite_eq_left hp]; omega
  · rw [ite_eq_right hp]; omega

/-- The negative statistic $\mathrm{neg}(\Phi^B(\pi))$ equals the number of negative entries in the
one-line cycle concatenation $\tau = \mathrm{tauOfSignedPerm}\,\pi$. -/
theorem negStat_phiB_eq_card_isNegative_tau {n : ℕ} (π : SignedPerm n) :
    negStat (phiB π) = #{k : Fin n | (tauOfSignedPerm π).IsNegative k} := by
  symm
  rw [negStat]
  let σ := (tauOfSignedPerm π).perm
  refine Finset.card_bij (fun k _ ↦ σ k) ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isNegative_tauOfSignedPerm_iff π k).mp (Finset.mem_filter.mp hk).2⟩
  · intro k₁ _ k₂ _ h; exact σ.injective h
  · intro i hi
    refine ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply i⟩
    rw [isNegative_tauOfSignedPerm_iff, show (tauOfSignedPerm π).perm (σ.symm i) = i from
      σ.apply_symm_apply i]
    exact (Finset.mem_filter.mp hi).2

private theorem tauOfSignedPerm_lt_iff_absLexLT {n : ℕ} (π : SignedPerm n) (p q : Fin n) :
    p < q ↔ absLexLT (phiB π ((tauOfSignedPerm π).perm p))
      (phiB π ((tauOfSignedPerm π).perm q)) := by
  let S := Finset.univ.filter (IsCycleMin π.perm)
  let key : Fin n → ℕ × ℕ := fun i ↦ ((phiB π i).1.natAbs, (phiB π i).2.natAbs)
  have hrk_emb : ∀ u : Fin #S, cycleMinRank π.perm (S.orderEmbOfFin rfl u) = u.val + 1 := by
    intro u
    rw [cycleMinRank_def]; congr 1
    have heq : Finset.univ.filter
          (fun ν : Fin n ↦ IsCycleMin π.perm ν ∧ ν < S.orderEmbOfFin rfl u) =
        (Finset.univ.filter (fun v : Fin #S ↦ v < u)).image (S.orderEmbOfFin rfl) := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨hmin, hlt⟩ ↦ ?_, fun ⟨v, hvlt, hv⟩ ↦ hv ▸
        ⟨(Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl v)).2,
          (S.orderEmbOfFin rfl).lt_iff_lt.mpr hvlt⟩⟩
      have hνS : ν ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ ν, hmin⟩
      rcases hνS with ⟨v, rfl⟩
      exact ⟨v, (S.orderEmbOfFin rfl).lt_iff_lt.mp hlt, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective]
    exact Finset.card_bij (fun v hv ↦ (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : Fin u.val))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun w _ ↦ ⟨⟨w.1, lt_trans w.2 u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
      |>.trans (by simp)
  have hmap_key : (((stdCycleFirstHalvesList π).map pmAbsFin).map key) =
      (List.finRange #S).flatMap (fun u ↦
        (List.range (unsignedCycleLen π.perm (S.orderEmbOfFin rfl u))).map
          (fun r ↦ (u.val + 1, r + 1))) := by
    simp only [stdCycleFirstHalvesList, stdCycleMinList, List.map_flatMap, List.flatMap_map,
      stdCycleFirstHalf, List.map_map]
    congr 1; funext u
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply, pmAbsFin_pow_signedPermToPmPerm, pmAbsFin_posMemPmSet, key]
    have hmin : IsCycleMin π.perm (S.orderEmbOfFin rfl u) :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl u)).2
    have hμ : cycleMinOf π.perm ((π.perm ^ r) (S.orderEmbOfFin rfl u)) = S.orderEmbOfFin rfl u :=
      cycleMinOf_pow hmin r
    have hrlt : r < unsignedCycleLen π.perm (S.orderEmbOfFin rfl u) := List.mem_range.mp hr
    have h1 : (phiB π ((π.perm ^ r) (S.orderEmbOfFin rfl u))).1.natAbs = u.val + 1 := by
      rw [phiB_natAbs_fst, hμ, hrk_emb]
    have h2 : (phiB π ((π.perm ^ r) (S.orderEmbOfFin rfl u))).2.natAbs = r + 1 := by
      rw [phiB_natAbs_snd, hμ, cycleLoc_pow π.perm _ hrlt]
    exact Prod.ext h1 h2
  have hpw : (((stdCycleFirstHalvesList π).map pmAbsFin).map key).Pairwise pairLexLT := by
    rw [hmap_key, List.pairwise_flatMap]
    refine ⟨fun u _ ↦ ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_map, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_range]
      exact pairLexLT_iff.mpr (Or.inr ⟨rfl, by omega⟩)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hx y hy
      rcases List.mem_map.mp hx with ⟨r₁, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨r₂, _, rfl⟩
      simp only [List.getElem_finRange] at *
      exact pairLexLT_iff.mpr (Or.inl (by simp [hij]))
  let σ := (tauOfSignedPerm π).perm
  have hget : ∀ m : Fin n,
      (((stdCycleFirstHalvesList π).map pmAbsFin).map key)[m.val]'(by
        simp [length_stdCycleFirstHalvesList]) = key (σ m) := fun m ↦ by
    rw [List.getElem_map]; exact congrArg key (tauOfSignedPerm_perm_apply π m).symm
  have hmono : ∀ a b : Fin n, a < b → pairLexLT (key (σ a)) (key (σ b)) := fun a b hab ↦ by
    rw [← hget a, ← hget b]
    exact List.pairwise_iff_getElem.mp hpw a.val b.val _ _ hab
  constructor
  · intro hpq
    have hne : key (σ p) ≠ key (σ q) := fun heq ↦ by
      have := hmono p q hpq; rw [heq] at this; exact pairLexLT_irrefl _ this
    exact (absLexLT_iff_pairLexLT_of_natAbs_ne hne).mpr (hmono p q hpq)
  · intro habs
    have hne_pq : p ≠ q := fun heq ↦ by subst heq; exact (absLexLT_iff.mp habs).2 rfl
    have hne_key : key (σ p) ≠ key (σ q) := fun heq ↦
      hne_pq (σ.injective ((isTypeBRGWordFirst_iff.mp (isTypeBRGWordFirst_phiB π)).2.1 heq))
    have hpl := (absLexLT_iff_pairLexLT_of_natAbs_ne hne_key).mp habs
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact hlt
    · exact absurd rfl hne_pq
    · exact absurd (pairLexLT_trans hpl (hmono q p hgt)) (pairLexLT_irrefl _)

/-- The type $B$ inversion statistic $\mathrm{inv}_B(\Phi^B(\pi))$ equals the standard symmetric
group inversion count $\mathrm{inv}(|\tau|)$ of the unsigned permutation
$(\mathrm{tauOfSignedPerm}\,\pi).\mathrm{perm}$. -/
theorem invB_phiB_eq_inversionCount_tau {n : ℕ} (π : SignedPerm n) :
    invB (phiB π) = (tauOfSignedPerm π).perm.inversionCount := by
  symm
  rw [Equiv.Perm.inversionCount_eq_card_filter, invB]
  let σ := (tauOfSignedPerm π).perm
  refine Finset.card_bij (fun pq _ ↦ (σ pq.2, σ pq.1)) ?_ ?_ ?_
  · intro ⟨p, q⟩ hpq
    rcases Finset.mem_filter.mp hpq with ⟨_, hpq_lt, hσ_lt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_lt,
      (tauOfSignedPerm_lt_iff_absLexLT π p q).mp hpq_lt⟩
  · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (σ.injective h.2) (σ.injective h.1)
  · rintro ⟨i, j⟩ hij
    rcases Finset.mem_filter.mp hij with ⟨_, hij_lt, habs⟩
    have hj_eq : (tauOfSignedPerm π).perm (σ.symm j) = j := σ.apply_symm_apply j
    have hi_eq : (tauOfSignedPerm π).perm (σ.symm i) = i := σ.apply_symm_apply i
    refine ⟨(σ.symm j, σ.symm i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      Prod.ext hi_eq hj_eq⟩
    · apply (tauOfSignedPerm_lt_iff_absLexLT π (σ.symm j) (σ.symm i)).mpr
      rwa [hj_eq, hi_eq]
    · rwa [hi_eq, hj_eq]

/-! ### Explicit nine-element examples for $\Phi^B$, $\mathrm{inv}_B$, $\mathrm{neg}$, and $\tau$ -/

private theorem phiB_of_eq {n : ℕ} (π : SignedPerm n) (i μ : Fin n) (rk loc : ℕ)
    (hμ : IsCycleMin π.perm μ) (hpow : (π.perm ^ loc) μ = i)
    (hlt : loc < #{j : Fin n | π.perm.SameCycle μ j})
    (hrk : #{ν : Fin n | IsCycleMin π.perm ν ∧ ν < μ} + 1 = rk) :
    phiB π i =
      ((if Odd #{j ∈ Finset.univ.filter (π.perm.SameCycle μ) | π.IsNegative j} then -1 else 1) *
          (rk : ℤ),
        (if ¬ Odd #{r ∈ Finset.range loc | π.IsNegative ((π.perm ^ r) μ)} then 1 else -1) *
          ((loc : ℤ) + 1)) := by
  have hμi : cycleMinOf π.perm i = μ :=
    cycleMinOf_eq_iff.mpr ⟨hμ, ⟨(loc : ℤ), by simpa using hpow⟩⟩
  have hlt' : loc < unsignedCycleLen π.perm μ := by rwa [unsignedCycleLen_def]
  have hloci : cycleLoc π.perm μ i = loc := by rw [← hpow]; exact cycleLoc_pow π.perm μ hlt'
  have hrk' : cycleMinRank π.perm μ = rk := by rwa [cycleMinRank_def]
  have h1 := isNonSplitBaseAt_iff_odd_card_neg π μ
  have h2 := phiB_snd_sign_iff_odd π μ loc
  rw [phiB_apply]
  dsimp only
  rw [hμi, hloci, hrk']
  by_cases ha : IsNonSplitBaseAt π μ <;>
    by_cases hb : 0 < (((signedPermToPmPerm π) ^ loc) (posMemPmSet μ)).1
  · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left (h1.mp ha), ite_eq_left (h2.mp hb)]
  · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left (h1.mp ha), ite_eq_right (mt h2.mpr hb)]
  · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right (mt h1.mpr ha), ite_eq_left (h2.mp hb)]
  · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right (mt h1.mpr ha), ite_eq_right (mt h2.mpr hb)]

private theorem invB_eq_card_natAbs {n : ℕ} (ω : Fin n → ℤ × ℤ) :
    invB ω = #{p : Fin n × Fin n | p.1 < p.2 ∧
      (((ω p.2).1.natAbs < (ω p.1).1.natAbs ∨
        ((ω p.2).1.natAbs = (ω p.1).1.natAbs ∧ (ω p.2).2.natAbs ≤ (ω p.1).2.natAbs)) ∧
        ω p.2 ≠ ω p.1)} := by
  simp only [invB, absLexLT_iff, absLexLE_iff]

/-- Nine-element signed permutation $(1, -7)(-1, 7)(2, -5, 4, -9)(-2, 5, -4, 9)(3, 8, -3, -8)
(6, -6) \in B_9$ with two split cycle pairs and two non-split cycles. -/
def examRG1SplitPerm : SignedPerm 9 where
  perm := Equiv.swap (0 : Fin 9) 6 *
    (Equiv.swap 1 8 * Equiv.swap 1 3 * Equiv.swap 1 4) * Equiv.swap 2 7
  sign := ![(true : Bool), true, false, true, true, true, true, true, true]

/-- Verification of $\Phi^B$ on `examRG1SplitPerm`:
$[(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (-4, 1), (1, -2), (-3, 2), (2, -4)]$. -/
theorem phiB_examRG1SplitPerm :
    phiB examRG1SplitPerm =
      ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (-4, 1), (1, -2), (-3, 2), (2, -4)] := by
  funext i
  fin_cases i
  · change phiB examRG1SplitPerm 0 = (1, 1)
    rw [phiB_of_eq examRG1SplitPerm 0 0 1 0 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1SplitPerm 1 = (2, 1)
    rw [phiB_of_eq examRG1SplitPerm 1 1 2 0 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1SplitPerm 2 = (-3, 1)
    rw [phiB_of_eq examRG1SplitPerm 2 2 3 0 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1SplitPerm 3 = (2, 3)
    rw [phiB_of_eq examRG1SplitPerm 3 1 2 2 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1SplitPerm 4 = (2, -2)
    rw [phiB_of_eq examRG1SplitPerm 4 1 2 1 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1SplitPerm 5 = (-4, 1)
    rw [phiB_of_eq examRG1SplitPerm 5 5 4 0 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1SplitPerm 6 = (1, -2)
    rw [phiB_of_eq examRG1SplitPerm 6 0 1 1 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1SplitPerm 7 = (-3, 2)
    rw [phiB_of_eq examRG1SplitPerm 7 2 3 1 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1SplitPerm 8 = (2, -4)
    rw [phiB_of_eq examRG1SplitPerm 8 1 2 3 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide

/-- Nine-element signed permutation $(1, -7)(-1, 7)(2, -5, 4, -9, -2, 5, -4, 9)(3, 8, -3, -8)
(6, -6) \in B_9$ with one split cycle pair and three non-split cycles. -/
def examRG1NonSplitPerm : SignedPerm 9 where
  perm := Equiv.swap (0 : Fin 9) 6 *
    (Equiv.swap 1 8 * Equiv.swap 1 3 * Equiv.swap 1 4) * Equiv.swap 2 7
  sign := ![(true : Bool), true, false, true, true, true, true, true, false]

/-- Verification of $\Phi^B$ on `examRG1NonSplitPerm`:
$[(1, 1), (-2, 1), (-3, 1), (-2, 3), (-2, -2), (-4, 1), (1, -2), (-3, 2), (-2, -4)]$. -/
theorem phiB_examRG1NonSplitPerm :
    phiB examRG1NonSplitPerm =
      ![(1, 1), (-2, 1), (-3, 1), (-2, 3), (-2, -2), (-4, 1), (1, -2), (-3, 2), (-2, -4)] := by
  funext i
  fin_cases i
  · change phiB examRG1NonSplitPerm 0 = (1, 1)
    rw [phiB_of_eq examRG1NonSplitPerm 0 0 1 0 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1NonSplitPerm 1 = (-2, 1)
    rw [phiB_of_eq examRG1NonSplitPerm 1 1 2 0 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1NonSplitPerm 2 = (-3, 1)
    rw [phiB_of_eq examRG1NonSplitPerm 2 2 3 0 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1NonSplitPerm 3 = (-2, 3)
    rw [phiB_of_eq examRG1NonSplitPerm 3 1 2 2 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1NonSplitPerm 4 = (-2, -2)
    rw [phiB_of_eq examRG1NonSplitPerm 4 1 2 1 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1NonSplitPerm 5 = (-4, 1)
    rw [phiB_of_eq examRG1NonSplitPerm 5 5 4 0 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1NonSplitPerm 6 = (1, -2)
    rw [phiB_of_eq examRG1NonSplitPerm 6 0 1 1 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1NonSplitPerm 7 = (-3, 2)
    rw [phiB_of_eq examRG1NonSplitPerm 7 2 3 1 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide
  · change phiB examRG1NonSplitPerm 8 = (-2, -4)
    rw [phiB_of_eq examRG1NonSplitPerm 8 1 2 3 (isCycleMin_iff.mpr (by decide)) (by decide)
      (by decide) (by simp only [isCycleMin_iff]; decide)]; decide

/-- Verification of $\mathrm{inv}_B = 12$, $\mathrm{neg} = 3$, and $\mathrm{finv} = 27$ on
$\Phi^B(\mathrm{examRG1NonSplitPerm})$, together with `(tauOfSignedPerm).perm.inversionCount = 12`
and `#{k | (tauOfSignedPerm).IsNegative k} = 3`. -/
theorem stats_examRG1NonSplitPerm :
    invB (phiB examRG1NonSplitPerm) = 12 ∧
      negStat (phiB examRG1NonSplitPerm) = 3 ∧
      finv (phiB examRG1NonSplitPerm) = 27 ∧
      (tauOfSignedPerm examRG1NonSplitPerm).perm.inversionCount = 12 ∧
      #{k : Fin 9 | (tauOfSignedPerm examRG1NonSplitPerm).IsNegative k} = 3 := by
  have hinv : invB (phiB examRG1NonSplitPerm) = 12 := by
    rw [phiB_examRG1NonSplitPerm, invB_eq_card_natAbs]; decide
  have hneg : negStat (phiB examRG1NonSplitPerm) = 3 := by
    rw [phiB_examRG1NonSplitPerm]; decide
  have hfinv : finv (phiB examRG1NonSplitPerm) = 27 := by
    rw [finv, hinv, hneg]
  exact ⟨hinv, hneg, hfinv, (invB_phiB_eq_inversionCount_tau examRG1NonSplitPerm).symm.trans hinv,
    (negStat_phiB_eq_card_isNegative_tau examRG1NonSplitPerm).symm.trans hneg⟩

end Papers.arxiv_2401_08365
