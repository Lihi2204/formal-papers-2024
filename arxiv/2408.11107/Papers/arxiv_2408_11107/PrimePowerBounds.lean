module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim L. Alderson, "Bounds on MLDR Codes Over
   ℤ pt", arXiv:2408.11107, https://arxiv.org/abs/2408.11107, DOI:
   https://doi.org/10.1109/tit.2025.3579249. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11107.Defs
public import Papers.arxiv_2408_11107.PrimeBounds
import Papers.arxiv_2408_11107.PhiProperties

/-!
# Bounds for Linear and MLDR Codes Over Prime-Power Alphabets $\mathbb{Z}_{p^t}$

This module formalizes Sections 3.2 and 3.3 of Tim L. Alderson, *"Bounds on MLDR Codes Over
$\mathbb{Z}_{p^t}$"* (`arXiv:2408.11107v3`, `MLDR_Codes_v2.tex` lines 604–722), under standard
Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` coding-theory carriers:

* **Socle scaling (`mldrMaxLeeMinDist_le_pow_sub_one_mul_one`)**: via the $p^{t - 1}$-scaled Lee
  embedding of `LinearCode.socleCode`, every prime $p$ and $t \ge 1$ satisfies
  $\Phi(n, K, p^t) \le p^{t - 1} \Phi(n, K, p)$.
* **Equality-attaining families (`primePowScalarIdentityGen`, `primePowIdentityAllOnesGen`,
  `mldrMaxLeeMinDist_self_eq_pow_sub_one`, `mldrMaxLeeMinDist_succ_self_eq_two_mul_pow`)**: the
  $p^{t - 1} I_K$ and $p^{t - 1} [I_K \mid \mathbf{1}]$ codes over $\mathbb{Z}_{p^t}$, proving
  $\Phi(K, K, p^t) = p^{t - 1}$ for $K \ge 1$ and $\Phi(K + 1, K, p^t) = 2 p^{t - 1}$ when
  $p \in \{2, 3\}$ or $K \ge (p - 1) / 2$.
* **Main prime-power bounds and comparisons (`mldrMaxLeeMinDist_le_main_general`,
  `mldrMaxLeeMinDist_le_main_not_mds`, `mldrMaxLeeMinDist_le_main_mds`,
  `main_theorem_prime_power_bounds`, `main_not_mds_lt_main_general_of_sub_add_one_lt`,
  `main_mds_le_and_lt_main_general`, `example5225_mldr_witness`)**: the four-part main theorem on
  $\Phi(n, K, p^t)$, regime comparisons, and a non-free $[5, 2]$ MLDR witness over
  $\mathbb{Z}_{5^2}$ attaining $\Phi(5, 2, 5^2) = 25$.
* **Socle MDR/MDS equivalence and Lee-distance criterion (`isMDR_iff_isMDS_socleCode_paper`,
  `isMDR_of_pow_mul_avgNonzeroLeeWeight_lt_leeMinDist`)**: equivalence between `LinearCode.IsMDR`
  and `IsMDS` of the socle code, and the criterion forcing `IsMDR` (and classical Singleton
  cardinality equality for free codes) whenever $d_L(\mathcal{C}) > p^{t - 1} \mu_p (n - K)$.
* **Codes over $\mathbb{Z}_{2^t}$ (`mdr_two_pow_cases`, `mldrMaxLeeMinDist_two_pow_le`,
  `mldrMaxLeeMinDist_two_pow_rank_one`, `not_mldr_two_pow_bound_at_rank_one`)**: three-branch
  Lee-distance classification of MDR codes over $\mathbb{Z}_{2^t}$ and the bound
  $\Phi(n, K, 2^t) \le 2^{t - 1} (n - K)$ for $K \ge 2$ and $n > K + 1$, paired with the exact
  rank-one evaluation $\Phi(n, 1, 2^t) = 2^{t - 1} n$.

## Main declarations

* `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_le_pow_sub_one_mul_one`,
  `Papers.«arxiv-2408.11107».primePowScalarIdentityGen`,
  `Papers.«arxiv-2408.11107».primePowScalarIdentityGen_code_params`,
  `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_self_eq_pow_sub_one`,
  `Papers.«arxiv-2408.11107».primePowIdentityAllOnesGen`,
  `Papers.«arxiv-2408.11107».primePowIdentityAllOnesGen_code_params`,
  `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_succ_self_eq_two_mul_pow`.
* `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_le_main_general`,
  `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_le_main_not_mds`,
  `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_le_main_mds`,
  `Papers.«arxiv-2408.11107».main_theorem_prime_power_bounds`,
  `Papers.«arxiv-2408.11107».main_not_mds_lt_main_general_of_sub_add_one_lt`,
  `Papers.«arxiv-2408.11107».main_mds_le_and_lt_main_general`,
  `Papers.«arxiv-2408.11107».example5225Gen`,
  `Papers.«arxiv-2408.11107».example5225_mldr_witness`.
* `Papers.«arxiv-2408.11107».isMDR_iff_isMDS_socleCode_paper`,
  `Papers.«arxiv-2408.11107».isMDR_of_pow_mul_avgNonzeroLeeWeight_lt_leeMinDist`,
  `Papers.«arxiv-2408.11107».mdr_two_pow_cases`,
  `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_two_pow_le`,
  `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_two_pow_rank_one`,
  `Papers.«arxiv-2408.11107».not_mldr_two_pow_bound_at_rank_one`.

## Source correspondence

* `MLDR_Codes_v2.tex` (`arXiv:2408.11107v3`, Sections 3.2–3.3,
  lines 604–722): Lemma `\label{lem: Phi p^t}` (Eq. `\label{eqn: Phi p^t}`),
  Example `\label{example: n=k, prime power}`, Example `\label{example: n=k+1, prime power}`,
  Theorem `\label{thm: main thm}` (Eqs. `\label{eqn: Main general}`, `\label{eqn: Main NotMDS}`,
  `\label{eqn: Main MDS}`, `\label{eqn: Main MDS n less than K}`),
  Lemma `\label{lem: MDR iff MDS Socle}`, Lemma `\label{lem: LDimpliesMDS prime power}`,
  Lemma `\label{lem: MDR even case}`, and Corollary `\label{lem: LDimpliesMDS even prime power}`.

## Formalization notes

* In Section 3.3 of `arXiv:2408.11107v3`, Corollary `\label{lem: LDimpliesMDS even prime power}`
  (lines 716–721) states that if $n > K + 1$, then $\Phi(n, K, 2^t) \le 2^{t - 1}(n - K)$, deduced
  from Lemma `\label{lem: MDR even case}`. Because the first alternative of
  Lemma `\label{lem: MDR even case}` permits MDR codes of rank $K = 1$ at any length $n$ with
  $d_L(\mathcal{C}) \le n \cdot 2^{t - 1}$ (realized by the scaled repetition code spanned by
  $(2^{t - 1}, \dots, 2^{t - 1})$), at $K = 1$ one has $\Phi(n, 1, 2^t) = 2^{t - 1} n >
  2^{t - 1}(n - 1)$ for every $t \ge 1$ and $n > 2$ (`mldrMaxLeeMinDist_two_pow_rank_one`,
  `not_mldr_two_pow_bound_at_rank_one`, `not_mldr_two_pow_bound_three_one_two`). Requiring
  $K \ge 2$ excludes the $K = 1$ MDR branch and makes the corollary hold universally
  (`mldrMaxLeeMinDist_two_pow_le`).
-/

public section

namespace Papers.arxiv_2408_11107

open TauCeti InformationTheory.Coding
open scoped Matrix

/-! ### 1. Socle Lee-Distance Scaling and $\Phi(n, K, p^t) \le p^{t - 1} \Phi(n, K, p)$ -/

private lemma leeNorm_primePowWordEmbed {p t : ℕ} (ht : 1 ≤ t) {ι : Type*} [Fintype ι]
    (u : ι → ZMod p) :
    leeNorm (primePowWordEmbed p t ht ι u) = p ^ (t - 1) * leeNorm u := by
  have hmul : p * p ^ (t - 1) = p ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht]
  rw [primePowWordEmbed_def]
  simp_rw [ZMod.primePowMulHom_def]
  exact leeNorm_mulCastHom hmul u

private lemma toAddSubgroup_ne_bot_of_ne_bot {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {C : Submodule R M} (hC : C ≠ ⊥) :
    C.toAddSubgroup ≠ ⊥ := by
  intro h
  apply hC
  ext x
  exact ⟨fun hx ↦ AddSubgroup.mem_bot.mp (h ▸ hx),
    fun hx ↦ (Submodule.mem_bot _).mp hx ▸ C.zero_mem⟩

private lemma leeMinDist_bot_linearCode {q : ℕ} {ι : Type*} [Fintype ι] :
    Set.leeMinDist ((⊥ : LinearCode (ZMod q) ι) : Set (ι → ZMod q)) = 0 := by
  refine Set.leeMinDist_eq_zero_of_subsingleton fun x hx y hy ↦ ?_
  rw [SetLike.mem_coe, Submodule.mem_bot] at hx hy
  exact hx.trans hy.symm

/-- Socle Lee-distance scaling: for any prime `p`, `1 ≤ t`, and linear code
`C ≤ ι → ZMod (p ^ t)`, the minimum Lee distance of `C` is bounded above by that of its socle
`C.socle`, which equals `p ^ (t - 1)` times the minimum Lee distance of `C.socleCode ht`. -/
private lemma leeMinDist_le_and_socle_eq_pow_mul_socleCode {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ι : Type*} [Fintype ι] (C : LinearCode (ZMod (p ^ t)) ι) :
    Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) ≤
        Set.leeMinDist (C.socle : Set (ι → ZMod (p ^ t))) ∧
      Set.leeMinDist (C.socle : Set (ι → ZMod (p ^ t))) =
        p ^ (t - 1) * Set.leeMinDist (C.socleCode ht : Set (ι → ZMod p)) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  by_cases hC : C = ⊥
  · subst hC
    rw [LinearCode.socle_bot, LinearCode.socleCode_bot ht hp.ne_zero,
      leeMinDist_bot_linearCode, leeMinDist_bot_linearCode, mul_zero]
    exact ⟨le_rfl, rfl⟩
  · have hrank_ne : AddCommGroup.pRank C p ≠ 0 :=
      fun h0 ↦ hC ((LinearCode.pRank_eq_zero_iff C).mpr h0)
    have hfin_ne : Module.finrank (ZMod p) (C.socleCode ht) ≠ 0 := by
      rwa [← LinearCode.pRank_eq_finrank_socleCode ht C]
    have hS_ne : C.socleCode ht ≠ ⊥ := by
      rintro hbot
      rw [hbot, finrank_bot] at hfin_ne
      exact hfin_ne rfl
    obtain ⟨u, hu_mem, hu_ne, hu_norm⟩ :=
      Set.exists_leeNorm_eq_leeMinDist (toAddSubgroup_ne_bot_of_ne_bot hS_ne)
    let x := primePowWordEmbed p t ht ι u
    have hx_C : x ∈ C := (LinearCode.mem_socleCode_iff (ht := ht)).mp hu_mem
    have hx_soc : x ∈ C.socle := by
      have hmem : x ∈ C.toAddSubgroup ⊓ (primePowWordEmbed p t ht ι).range :=
        ⟨hx_C, u, rfl⟩
      rwa [← C.socle_eq_inf_range_primePowWordEmbed ht hp.ne_zero] at hmem
    have hx_ne : x ≠ 0 := fun h0 ↦
      hu_ne (primePowWordEmbed_injective ht hp.ne_zero ι
        (h0.trans (map_zero (primePowWordEmbed p t ht ι)).symm))
    have hsoc_nontriv : (C.socle : Set (ι → ZMod (p ^ t))).Nontrivial :=
      ⟨0, C.socle.zero_mem, x, hx_soc, hx_ne.symm⟩
    have hle_soc :
        Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) ≤
          Set.leeMinDist (C.socle : Set (ι → ZMod (p ^ t))) :=
      Set.leeMinDist_le_of_subset hsoc_nontriv C.socle_le
    have hsoc_ne : C.socle ≠ ⊥ := fun hbot ↦ hx_ne ((Submodule.mem_bot _).mp (hbot ▸ hx_soc))
    have hsoc_le :
        Set.leeMinDist (C.socle : Set (ι → ZMod (p ^ t))) ≤
          p ^ (t - 1) * Set.leeMinDist (C.socleCode ht : Set (ι → ZMod p)) := by
      have h1 := Set.leeMinDist_le_leeNorm C.socle.zero_mem hx_soc hx_ne
      rwa [leeNorm_primePowWordEmbed ht u, hu_norm] at h1
    have hle_soc_dist :
        p ^ (t - 1) * Set.leeMinDist (C.socleCode ht : Set (ι → ZMod p)) ≤
          Set.leeMinDist (C.socle : Set (ι → ZMod (p ^ t))) := by
      rw [show (C.socle : Set (ι → ZMod (p ^ t))) = (C.socle.toAddSubgroup : Set _) from rfl,
        Set.le_leeMinDist_iff_leeNorm (toAddSubgroup_ne_bot_of_ne_bot hsoc_ne)]
      intro y hy hy0
      have hy_inf : y ∈ C.toAddSubgroup ⊓ (primePowWordEmbed p t ht ι).range := by
        rwa [← C.socle_eq_inf_range_primePowWordEmbed ht hp.ne_zero]
      obtain ⟨hyC, v, rfl⟩ := hy_inf
      have hv_mem : v ∈ C.socleCode ht := (LinearCode.mem_socleCode_iff (ht := ht)).mpr hyC
      have hv0 : v ≠ 0 := by
        rintro rfl
        exact hy0 (map_zero _)
      rw [leeNorm_primePowWordEmbed ht v]
      exact Nat.mul_le_mul_left _
        (Set.leeMinDist_le_leeNorm (C.socleCode ht).zero_mem hv_mem hv0)
    exact ⟨hle_soc, le_antisymm hsoc_le hle_soc_dist⟩

private lemma leeMinDist_le_pow_sub_one_mul_socleCode {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ι : Type*} [Fintype ι] (C : LinearCode (ZMod (p ^ t)) ι) :
    Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) ≤
      p ^ (t - 1) * Set.leeMinDist (C.socleCode ht : Set (ι → ZMod p)) := by
  obtain ⟨h1, h2⟩ := leeMinDist_le_and_socle_eq_pow_mul_socleCode ht C
  exact h1.trans_eq h2

/-- Prime-power scaling upper bound on $\Phi(n, K, p^t)$: for any prime `p` and `1 ≤ t`,
`mldrMaxLeeMinDist n K p t ≤ p ^ (t - 1) * mldrMaxLeeMinDist n K p 1`. -/
theorem mldrMaxLeeMinDist_le_pow_sub_one_mul_one {n K p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) :
    mldrMaxLeeMinDist n K p t ≤ p ^ (t - 1) * mldrMaxLeeMinDist n K p 1 := by
  rw [mldrMaxLeeMinDist_def]
  let S := {d | ∃ C : LinearCode (ZMod (p ^ t)) (Fin n),
    AddCommGroup.pRank C p = K ∧ Set.leeMinDist (C : Set (Fin n → ZMod (p ^ t))) = d}
  change sSup S ≤ _
  rcases S.eq_empty_or_nonempty with hEmpty | hNonempty
  · rw [hEmpty, csSup_empty]
    exact Nat.zero_le _
  · refine csSup_le hNonempty ?_
    rintro d ⟨C, hrank, rfl⟩
    have hsoc := leeMinDist_le_pow_sub_one_mul_socleCode ht C
    have hprime := leeMinDist_le_mldrMaxLeeMinDist_one (C.socleCode ht)
    rw [Fintype.card_fin, ← LinearCode.pRank_eq_finrank_socleCode ht C, hrank] at hprime
    exact hsoc.trans (Nat.mul_le_mul_left _ hprime)

/-! ### 2. Lifting Prime-Field Codes and Generator Matrices to $\mathbb{Z}_{p^t}$ -/

/-- Internal helper embedding a linear code `D ≤ ι → ZMod p` into `LinearCode (ZMod (p ^ t)) ι`
along `primePowWordEmbed p t ht ι`. -/
private def liftPrimeCode {p t : ℕ} (ht : 1 ≤ t) {ι : Type*} (D : LinearCode (ZMod p) ι) :
    LinearCode (ZMod (p ^ t)) ι :=
  AddSubgroup.toZModSubmodule (p ^ t) (D.toAddSubgroup.map (primePowWordEmbed p t ht ι))

private lemma socleCode_liftPrimeCode {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) {ι : Type*}
    (D : LinearCode (ZMod p) ι) :
    (liftPrimeCode ht D).socleCode ht = D := by
  have hp : p.Prime := Fact.out
  ext u
  rw [LinearCode.mem_socleCode_iff, liftPrimeCode, AddSubgroup.mem_toZModSubmodule,
    AddSubgroup.mem_map]
  exact ⟨fun ⟨v, hv, hvu⟩ ↦ (primePowWordEmbed_injective ht hp.ne_zero ι hvu) ▸ hv,
    fun hu ↦ ⟨u, hu, rfl⟩⟩

private lemma socle_liftPrimeCode {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) {ι : Type*}
    (D : LinearCode (ZMod p) ι) :
    (liftPrimeCode ht D).socle = liftPrimeCode ht D := by
  have hp : p.Prime := Fact.out
  apply Submodule.toAddSubgroup_injective
  rw [(liftPrimeCode ht D).socle_eq_inf_range_primePowWordEmbed ht hp.ne_zero, inf_eq_left]
  rintro x hx
  rw [liftPrimeCode, AddSubgroup.toZModSubmodule_toAddSubgroup, AddSubgroup.mem_map] at hx
  obtain ⟨u, -, rfl⟩ := hx
  exact ⟨u, rfl⟩

private lemma pRank_liftPrimeCode {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) {ι : Type*} [Finite ι]
    (D : LinearCode (ZMod p) ι) :
    AddCommGroup.pRank (liftPrimeCode ht D) p = Module.finrank (ZMod p) D := by
  rw [LinearCode.pRank_eq_finrank_socleCode ht, socleCode_liftPrimeCode]

private lemma leeMinDist_liftPrimeCode {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) {ι : Type*}
    [Fintype ι] (D : LinearCode (ZMod p) ι) :
    Set.leeMinDist (liftPrimeCode ht D : Set (ι → ZMod (p ^ t))) =
      p ^ (t - 1) * Set.leeMinDist (D : Set (ι → ZMod p)) := by
  obtain ⟨-, h2⟩ := leeMinDist_le_and_socle_eq_pow_mul_socleCode ht (liftPrimeCode ht D)
  rwa [socle_liftPrimeCode ht D, socleCode_liftPrimeCode ht D] at h2

private lemma range_vecMulLinear_eq_liftPrimeCode {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ρ ι : Type*} [Fintype ρ] (G₀ : Matrix ρ ι (ZMod p)) (G : Matrix ρ ι (ZMod (p ^ t)))
    (hG : ∀ r j, G r j = ZMod.primePowMulHom p t ht (G₀ r j)) :
    LinearMap.range G.vecMulLinear = liftPrimeCode ht G₀.generatedBy := by
  have hmul : p * p ^ (t - 1) = p ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht]
  ext x
  rw [LinearMap.mem_range, liftPrimeCode, AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_map]
  constructor
  · rintro ⟨a, rfl⟩
    let π : ZMod (p ^ t) →+* ZMod p := ZMod.castHom (Dvd.intro (p ^ (t - 1)) hmul) (ZMod p)
    refine ⟨(fun r ↦ π (a r)) ᵥ* G₀, Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩, ?_⟩
    ext j
    rw [primePowWordEmbed_apply_hom, Matrix.vecMulLinear_apply]
    simp only [Matrix.vecMul, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hG r j, ZMod.primePowMulHom_def]
    exact ZMod.mulCastHom_castHom_mul (p ^ (t - 1)) hmul (a r) (G₀ r j)
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨a₀, rfl⟩ := Matrix.mem_generatedBy_iff.mp hu
    refine ⟨fun r ↦ ((a₀ r).cast : ZMod (p ^ t)), ?_⟩
    ext j
    rw [Matrix.vecMulLinear_apply, primePowWordEmbed_apply_hom]
    simp only [Matrix.vecMul, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hG r j, ← ZMod.primePowMulHom_mul]

/-! ### 3. Equality-Attaining Prime-Power Generator Matrices ($n = K$ and $n = K + 1$) -/

/-- The $K \times K$ generator matrix $p^{t - 1} I_K$ over `ZMod (p ^ t)`. -/
def primePowScalarIdentityGen (K p t : ℕ) : Matrix (Fin K) (Fin K) (ZMod (p ^ t)) :=
  ((p : ZMod (p ^ t)) ^ (t - 1)) • (1 : Matrix (Fin K) (Fin K) (ZMod (p ^ t)))

/-- Definitional formula for `primePowScalarIdentityGen`. -/
theorem primePowScalarIdentityGen_def (K p t : ℕ) :
    primePowScalarIdentityGen K p t =
      ((p : ZMod (p ^ t)) ^ (t - 1)) • (1 : Matrix (Fin K) (Fin K) (ZMod (p ^ t))) := by rfl

/-- Entrywise formula for `primePowScalarIdentityGen`. -/
@[simp]
theorem primePowScalarIdentityGen_apply (K p t : ℕ) (i j : Fin K) :
    primePowScalarIdentityGen K p t i j =
      if i = j then (p : ZMod (p ^ t)) ^ (t - 1) else 0 := by
  rw [primePowScalarIdentityGen_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma zmod_cast_one_primePow {p t : ℕ} [Fact p.Prime] :
    ((1 : ZMod p).cast : ZMod (p ^ t)) = 1 := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  rw [ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one]

/-- Parameters of the linear code over `ZMod (p ^ t)` generated by
`primePowScalarIdentityGen K p t` (`p` prime, `1 ≤ t`, `1 ≤ K`): it has `p`-rank `K` and minimum
Lee distance `p ^ (t - 1)`, attains equality in `mldrMaxLeeMinDist_le_pow_sub_one_mul_one`, and is
MLDR. -/
theorem primePowScalarIdentityGen_code_params {K p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    (hK : 1 ≤ K) :
    AddCommGroup.pRank (LinearMap.range (primePowScalarIdentityGen K p t).vecMulLinear) p = K ∧
      Set.leeMinDist
        ((LinearMap.range (primePowScalarIdentityGen K p t).vecMulLinear :
          LinearCode (ZMod (p ^ t)) (Fin K)) : Set (Fin K → ZMod (p ^ t))) = p ^ (t - 1) ∧
      mldrMaxLeeMinDist K K p t = p ^ (t - 1) ∧
      mldrMaxLeeMinDist K K p t = p ^ (t - 1) * mldrMaxLeeMinDist K K p 1 ∧
      IsMLDR (LinearMap.range (primePowScalarIdentityGen K p t).vecMulLinear) := by
  have hp : p.Prime := Fact.out
  let G := primePowScalarIdentityGen K p t
  let G₀ : Matrix (Fin K) (Fin K) (ZMod p) := 1
  have hG₀_gen : G₀.generatedBy = (⊤ : LinearCode (ZMod p) (Fin K)) := by
    ext u
    simp only [Submodule.mem_top, iff_true, Matrix.mem_generatedBy_iff]
    exact ⟨u, Matrix.vecMul_one u⟩
  have hG_entry : ∀ i j : Fin K, G i j = ZMod.primePowMulHom p t ht (G₀ i j) := by
    intro i j
    simp only [G, G₀, primePowScalarIdentityGen_apply, Matrix.one_apply]
    split_ifs
    · rw [ZMod.primePowMulHom_apply, zmod_cast_one_primePow, one_mul]
    · rw [map_zero]
  have hrange : LinearMap.range G.vecMulLinear =
      liftPrimeCode ht (⊤ : LinearCode (ZMod p) (Fin K)) := by
    rw [← hG₀_gen]
    exact range_vecMulLinear_eq_liftPrimeCode ht G₀ G hG_entry
  obtain ⟨hdim, _, _, hlee_top, hmldr_one, _⟩ := top_code_prime_params (p := p) hK
  have hrank : AddCommGroup.pRank (LinearMap.range G.vecMulLinear) p = K := by
    rw [hrange, pRank_liftPrimeCode ht, hdim]
  have hlee :
      Set.leeMinDist
        ((LinearMap.range G.vecMulLinear : LinearCode (ZMod (p ^ t)) (Fin K)) :
          Set (Fin K → ZMod (p ^ t))) = p ^ (t - 1) := by
    rw [hrange, leeMinDist_liftPrimeCode ht, hlee_top, mul_one]
  have hmldr_eq : mldrMaxLeeMinDist K K p t = p ^ (t - 1) := by
    apply le_antisymm
    · have hub := mldrMaxLeeMinDist_le_pow_sub_one_mul_one (n := K) (K := K) (p := p) ht
      rwa [hmldr_one, mul_one] at hub
    · have hlo := leeMinDist_le_mldrMaxLeeMinDist (LinearMap.range G.vecMulLinear)
      rwa [Fintype.card_fin, hrank, hlee] at hlo
  have hmldr_scale : mldrMaxLeeMinDist K K p t = p ^ (t - 1) * mldrMaxLeeMinDist K K p 1 := by
    rw [hmldr_eq, hmldr_one, mul_one]
  have hisMLDR : IsMLDR (LinearMap.range G.vecMulLinear) := by
    rw [isMLDR_def, Fintype.card_fin, hrank, hlee, hmldr_eq]
    refine ⟨?_, rfl⟩
    intro hbot
    rw [hbot, leeMinDist_bot_linearCode] at hlee
    exact (pow_pos hp.pos (t - 1)).ne hlee
  exact ⟨hrank, hlee, hmldr_eq, hmldr_scale, hisMLDR⟩

/-- Exact evaluation of $\Phi(K, K, p^t)$: for any prime `p`, `1 ≤ t`, and `1 ≤ K`,
`mldrMaxLeeMinDist K K p t = p ^ (t - 1)`. -/
theorem mldrMaxLeeMinDist_self_eq_pow_sub_one {K p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    (hK : 1 ≤ K) :
    mldrMaxLeeMinDist K K p t = p ^ (t - 1) :=
  (primePowScalarIdentityGen_code_params ht hK).2.2.1

/-- The $K \times (K + 1)$ generator matrix $p^{t - 1} G_1 = p^{t - 1} [I_K \mid \mathbf{1}]$ over
`ZMod (p ^ t)`. -/
def primePowIdentityAllOnesGen (K p t : ℕ) : Matrix (Fin K) (Fin (K + 1)) (ZMod (p ^ t)) :=
  ((p : ZMod (p ^ t)) ^ (t - 1)) • identityAllOnesGen K (p ^ t)

/-- Definitional formula for `primePowIdentityAllOnesGen`. -/
theorem primePowIdentityAllOnesGen_def (K p t : ℕ) :
    primePowIdentityAllOnesGen K p t =
      ((p : ZMod (p ^ t)) ^ (t - 1)) • identityAllOnesGen K (p ^ t) := by rfl

/-- Entrywise formula for `primePowIdentityAllOnesGen`. -/
@[simp]
theorem primePowIdentityAllOnesGen_apply (K p t : ℕ) (r : Fin K) (j : Fin (K + 1)) :
    primePowIdentityAllOnesGen K p t r j =
      if j = Fin.last K then (p : ZMod (p ^ t)) ^ (t - 1)
      else if j.1 = r.1 then (p : ZMod (p ^ t)) ^ (t - 1) else 0 := by
  rw [primePowIdentityAllOnesGen_def, Matrix.smul_apply, identityAllOnesGen_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma primePowIdentityAllOnesGen_range_eq {K p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) :
    LinearMap.range (primePowIdentityAllOnesGen K p t).vecMulLinear =
      liftPrimeCode ht (identityAllOnesGen K p).generatedBy := by
  refine range_vecMulLinear_eq_liftPrimeCode ht (identityAllOnesGen K p)
    (primePowIdentityAllOnesGen K p t) fun r j ↦ ?_
  rw [primePowIdentityAllOnesGen_apply, identityAllOnesGen_apply]
  split_ifs
  · rw [ZMod.primePowMulHom_apply, zmod_cast_one_primePow, one_mul]
  · rw [ZMod.primePowMulHom_apply, zmod_cast_one_primePow, one_mul]
  · rw [map_zero]

private lemma primePowIdentityAllOnesGen_pRank_and_leeMinDist {K p t : ℕ} [Fact p.Prime]
    (ht : 1 ≤ t) (hK : 1 ≤ K) :
    AddCommGroup.pRank (LinearMap.range (primePowIdentityAllOnesGen K p t).vecMulLinear) p = K ∧
      Set.leeMinDist
        ((LinearMap.range (primePowIdentityAllOnesGen K p t).vecMulLinear :
          LinearCode (ZMod (p ^ t)) (Fin (K + 1))) :
          Set (Fin (K + 1) → ZMod (p ^ t))) = 2 * p ^ (t - 1) := by
  obtain ⟨hdim, _, _, hlee_prime, _⟩ := identityAllOnesGen_code_params (p := p) hK
  rw [primePowIdentityAllOnesGen_range_eq (K := K) (p := p) ht, pRank_liftPrimeCode ht,
    leeMinDist_liftPrimeCode ht, hdim, hlee_prime, mul_comm]
  exact ⟨rfl, rfl⟩

/-- Exact evaluation of $\Phi(K + 1, K, p^t)$ when `p = 2`, `p = 3`, or `(p - 1) / 2 ≤ K`
(`p` prime, `1 ≤ t`, `1 ≤ K`): `mldrMaxLeeMinDist (K + 1) K p t = 2 * p ^ (t - 1)`, attained by
the MLDR code `LinearMap.range (primePowIdentityAllOnesGen K p t).vecMulLinear`. -/
theorem mldrMaxLeeMinDist_succ_self_eq_two_mul_pow {K p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    (hK : 1 ≤ K) (h : (p = 2 ∨ p = 3) ∨ ((p : ℚ) - 1) / 2 ≤ (K : ℚ)) :
    mldrMaxLeeMinDist (K + 1) K p t = 2 * p ^ (t - 1) ∧
      mldrMaxLeeMinDist (K + 1) K p t = p ^ (t - 1) * mldrMaxLeeMinDist (K + 1) K p 1 ∧
      IsMLDR (LinearMap.range (primePowIdentityAllOnesGen K p t).vecMulLinear) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hrank, hlee⟩ := primePowIdentityAllOnesGen_pRank_and_leeMinDist (p := p) ht hK
  have hmldr1 : mldrMaxLeeMinDist (K + 1) K p 1 = 2 := mldrMaxLeeMinDist_succ_self_eq_two hK h
  have hmldr_eq : mldrMaxLeeMinDist (K + 1) K p t = 2 * p ^ (t - 1) := by
    apply le_antisymm
    · have hub := mldrMaxLeeMinDist_le_pow_sub_one_mul_one (n := K + 1) (K := K) (p := p) ht
      rwa [hmldr1, mul_comm] at hub
    · have hlo := leeMinDist_le_mldrMaxLeeMinDist
        (LinearMap.range (primePowIdentityAllOnesGen K p t).vecMulLinear)
      rwa [Fintype.card_fin, hrank, hlee] at hlo
  have hisMLDR : IsMLDR (LinearMap.range (primePowIdentityAllOnesGen K p t).vecMulLinear) := by
    rw [isMLDR_def, Fintype.card_fin, hrank, hlee, hmldr_eq]
    refine ⟨fun hbot ↦ ?_, rfl⟩
    rw [hbot, leeMinDist_bot_linearCode] at hlee
    exact (Nat.mul_pos (by omega) (pow_pos hp.pos (t - 1))).ne hlee
  exact ⟨hmldr_eq, by rw [hmldr_eq, hmldr1, mul_comm], hisMLDR⟩

/-- Parameters of the linear code over `ZMod (p ^ t)` generated by
`primePowIdentityAllOnesGen K p t` (`p` prime, `1 ≤ t`, `1 ≤ K`): it has `p`-rank `K` and minimum
Lee distance `2 * p ^ (t - 1)` (giving `2 * p ^ (t - 1) ≤ mldrMaxLeeMinDist (K + 1) K p t`), and
when `p = 2` or `p = 3` it attains equality in `mldrMaxLeeMinDist_le_pow_sub_one_mul_one` with
`mldrMaxLeeMinDist (K + 1) K p t = 2 * p ^ (t - 1)` and is MLDR. -/
theorem primePowIdentityAllOnesGen_code_params {K p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    (hK : 1 ≤ K) :
    AddCommGroup.pRank (LinearMap.range (primePowIdentityAllOnesGen K p t).vecMulLinear) p = K ∧
      Set.leeMinDist
        ((LinearMap.range (primePowIdentityAllOnesGen K p t).vecMulLinear :
          LinearCode (ZMod (p ^ t)) (Fin (K + 1))) :
          Set (Fin (K + 1) → ZMod (p ^ t))) = 2 * p ^ (t - 1) ∧
      2 * p ^ (t - 1) ≤ mldrMaxLeeMinDist (K + 1) K p t ∧
      (p = 2 ∨ p = 3 →
        mldrMaxLeeMinDist (K + 1) K p t = p ^ (t - 1) * mldrMaxLeeMinDist (K + 1) K p 1 ∧
          mldrMaxLeeMinDist (K + 1) K p t = 2 * p ^ (t - 1) ∧
          IsMLDR (LinearMap.range (primePowIdentityAllOnesGen K p t).vecMulLinear)) := by
  obtain ⟨hrank, hlee⟩ := primePowIdentityAllOnesGen_pRank_and_leeMinDist (p := p) ht hK
  have hlo : 2 * p ^ (t - 1) ≤ mldrMaxLeeMinDist (K + 1) K p t := by
    have h := leeMinDist_le_mldrMaxLeeMinDist
      (LinearMap.range (primePowIdentityAllOnesGen K p t).vecMulLinear)
    rwa [Fintype.card_fin, hrank, hlee] at h
  refine ⟨hrank, hlee, hlo, fun hp23 ↦ ?_⟩
  obtain ⟨heq, hscale, hmldr⟩ := mldrMaxLeeMinDist_succ_self_eq_two_mul_pow ht hK (Or.inl hp23)
  exact ⟨hscale, heq, hmldr⟩

/-! ### 4. Main Prime-Power Bounds, Regime Comparisons, and Non-Free $t = 2$ MLDR Witness -/

/-- General Singleton-defect upper bound on $\Phi(n, K, p^t)$ (`p` prime, `1 ≤ t`, `2 ≤ K ≤ n`):
`mldrMaxLeeMinDist n K p t ≤ p ^ (t - 1) * ⌊μ_p * (n - K + 1 - (n - K + 1) / (p + 1))⌋₊`. -/
theorem mldrMaxLeeMinDist_le_main_general {n K p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) (hK : 2 ≤ K)
    (hn : K ≤ n) :
    mldrMaxLeeMinDist n K p t ≤
      p ^ (t - 1) *
        ⌊ZMod.avgNonzeroLeeWeight p *
          ((n - K + 1 - (n - K + 1) / (p + 1) : ℕ) : ℚ)⌋₊ :=
  (mldrMaxLeeMinDist_le_pow_sub_one_mul_one ht).trans
    (Nat.mul_le_mul_left _ (mldrMaxLeeMinDist_le_floor_defect_floor_bound hK hn))

/-- Non-MDS length-regime upper bound on $\Phi(n, K, p^t)$ (`p` prime, `1 ≤ t`): when either
`p ≤ K ∧ K + 1 < n` or `2 ≤ K ∧ K ≤ p ∧ p + 1 < n`,
`mldrMaxLeeMinDist n K p t ≤ p ^ (t - 1) * ⌊μ_p * (n - K)⌋₊`. -/
theorem mldrMaxLeeMinDist_le_main_not_mds {n K p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    (h : (p ≤ K ∧ K + 1 < n) ∨ (2 ≤ K ∧ K ≤ p ∧ p + 1 < n)) :
    mldrMaxLeeMinDist n K p t ≤
      p ^ (t - 1) * ⌊ZMod.avgNonzeroLeeWeight p * ((n - K : ℕ) : ℚ)⌋₊ := by
  have h' : (p + 1 < n ∧ 2 ≤ K ∧ K ≤ p) ∨ (K + 1 < n ∧ p ≤ K) := by
    rcases h with ⟨hpK, hKn⟩ | ⟨hK2, hKp, hpn⟩
    · exact Or.inr ⟨hKn, hpK⟩
    · exact Or.inl ⟨hpn, hK2, hKp⟩
  exact (mldrMaxLeeMinDist_le_pow_sub_one_mul_one ht).trans
    (Nat.mul_le_mul_left _ (mldrMaxLeeMinDist_le_floor_of_not_mds_regime h'))

private lemma floor_mds_arg_add_one_eq {d p : ℕ} [Fact p.Prime] :
    ⌊ZMod.avgNonzeroLeeWeight p * (d : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) + 1⌋₊ =
      ⌊ZMod.avgNonzeroLeeWeight p * (d : ℚ) * (((p : ℚ) - 1) / (p : ℚ))⌋₊ + 1 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.one_le
  have hnn : (0 : ℚ) ≤ ZMod.avgNonzeroLeeWeight p * (d : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) :=
    mul_nonneg (mul_nonneg (ZMod.avgNonzeroLeeWeight_pos hp.two_le).le (Nat.cast_nonneg d))
      (div_nonneg (by linarith) hp_pos.le)
  exact Nat.floor_add_one hnn

/-- Short-length MDS-regime upper bound on $\Phi(n, K, p^t)$ (`p` prime, `1 ≤ t`, `3 ≤ K + 1`,
`K + 1 ≤ n`, `n ≤ p + 1`):
`mldrMaxLeeMinDist n K p t ≤ p ^ (t - 1) * ⌊μ_p * (n - K + 1) * ((p - 1) / p) + 1⌋₊`. -/
theorem mldrMaxLeeMinDist_le_main_mds {n K p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    (hK : 3 ≤ K + 1) (hKn : K + 1 ≤ n) (hnp : n ≤ p + 1) :
    mldrMaxLeeMinDist n K p t ≤
      p ^ (t - 1) *
        ⌊ZMod.avgNonzeroLeeWeight p * ((n - K + 1 : ℕ) : ℚ) *
          (((p : ℚ) - 1) / (p : ℚ)) + 1⌋₊ := by
  rw [floor_mds_arg_add_one_eq]
  exact (mldrMaxLeeMinDist_le_pow_sub_one_mul_one ht).trans
    (Nat.mul_le_mul_left _ (mldrMaxLeeMinDist_le_prime_mds_bound (by omega) (by omega) hnp))

/-- Four-part main upper-bound theorem on $\Phi(n, K, p^t)$ for prime `p`, `1 ≤ t`, and `2 ≤ K`:
(A) general defect bound for `K ≤ n`, (B) non-MDS regime bound when `p ≤ K ∧ K + 1 < n` or
`2 ≤ K ∧ K ≤ p ∧ p + 1 < n`, (C) MDS regime bound when `K + 1 ≤ n ∧ n ≤ p + 1`, and
(D) exact evaluation `mldrMaxLeeMinDist K K p t = p ^ (t - 1)` when `n = K`. -/
theorem main_theorem_prime_power_bounds {p t K : ℕ} [Fact p.Prime] (ht : 1 ≤ t) (hK : 2 ≤ K) :
    (∀ n : ℕ, K ≤ n →
      mldrMaxLeeMinDist n K p t ≤
        p ^ (t - 1) *
          ⌊ZMod.avgNonzeroLeeWeight p *
            ((n - K + 1 - (n - K + 1) / (p + 1) : ℕ) : ℚ)⌋₊) ∧
    (∀ n : ℕ, (p ≤ K ∧ K + 1 < n) ∨ (2 ≤ K ∧ K ≤ p ∧ p + 1 < n) →
      mldrMaxLeeMinDist n K p t ≤
        p ^ (t - 1) * ⌊ZMod.avgNonzeroLeeWeight p * ((n - K : ℕ) : ℚ)⌋₊) ∧
    (∀ n : ℕ, K + 1 ≤ n → n ≤ p + 1 →
      mldrMaxLeeMinDist n K p t ≤
        p ^ (t - 1) *
          ⌊ZMod.avgNonzeroLeeWeight p * ((n - K + 1 : ℕ) : ℚ) *
            (((p : ℚ) - 1) / (p : ℚ)) + 1⌋₊) ∧
    mldrMaxLeeMinDist K K p t = p ^ (t - 1) :=
  ⟨fun _ hn ↦ mldrMaxLeeMinDist_le_main_general ht hK hn,
   fun _ h ↦ mldrMaxLeeMinDist_le_main_not_mds ht h,
   fun _ hKn hnp ↦ mldrMaxLeeMinDist_le_main_mds ht (Nat.succ_le_succ hK) hKn hnp,
   mldrMaxLeeMinDist_self_eq_pow_sub_one ht (by omega)⟩

/-- Whenever `1 ≤ t`, `K ≤ n`, and `n - K + 1 < p + 1`, the non-MDS prime-power bound
`p ^ (t - 1) * ⌊μ_p * (n - K)⌋₊` is strictly smaller than the general Singleton-defect bound
`p ^ (t - 1) * ⌊μ_p * (n - K + 1 - (n - K + 1) / (p + 1))⌋₊` (and hence strictly improves the
upper bound on `mldrMaxLeeMinDist n K p t` whenever the non-MDS regime hypotheses hold). -/
theorem main_not_mds_lt_main_general_of_sub_add_one_lt {n K p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    (hKn : K ≤ n) (hlt : n - K + 1 < p + 1) :
    p ^ (t - 1) * ⌊ZMod.avgNonzeroLeeWeight p * ((n - K : ℕ) : ℚ)⌋₊ <
        p ^ (t - 1) *
          ⌊ZMod.avgNonzeroLeeWeight p *
            ((n - K + 1 - (n - K + 1) / (p + 1) : ℕ) : ℚ)⌋₊ ∧
      (((p ≤ K ∧ K + 1 < n) ∨ (2 ≤ K ∧ K ≤ p ∧ p + 1 < n)) →
        mldrMaxLeeMinDist n K p t <
          p ^ (t - 1) *
            ⌊ZMod.avgNonzeroLeeWeight p *
              ((n - K + 1 - (n - K + 1) / (p + 1) : ℕ) : ℚ)⌋₊) := by
  have hp : p.Prime := Fact.out
  have hstrict :
      p ^ (t - 1) * ⌊ZMod.avgNonzeroLeeWeight p * ((n - K : ℕ) : ℚ)⌋₊ <
        p ^ (t - 1) *
          ⌊ZMod.avgNonzeroLeeWeight p *
            ((n - K + 1 - (n - K + 1) / (p + 1) : ℕ) : ℚ)⌋₊ := by
    have hdiv : (n - K + 1) / (p + 1) = 0 := Nat.div_eq_of_lt hlt
    rw [hdiv, Nat.sub_zero]
    have hμ1 : (1 : ℚ) ≤ ZMod.avgNonzeroLeeWeight p := ZMod.one_le_avgNonzeroLeeWeight hp.two_le
    let x : ℚ := ZMod.avgNonzeroLeeWeight p * ((n - K : ℕ) : ℚ)
    have hx_nn : (0 : ℚ) ≤ x :=
      mul_nonneg (ZMod.avgNonzeroLeeWeight_pos hp.two_le).le (Nat.cast_nonneg _)
    have hfl_le : (⌊x⌋₊ : ℚ) ≤ x := Nat.floor_le hx_nn
    have hstep : (⌊x⌋₊ : ℚ) + 1 ≤ ZMod.avgNonzeroLeeWeight p * ((n - K + 1 : ℕ) : ℚ) := by
      have hcast : ((n - K + 1 : ℕ) : ℚ) = (n : ℚ) - (K : ℚ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hKn, Nat.cast_one]
      have hx_eq : x = ZMod.avgNonzeroLeeWeight p * ((n : ℚ) - (K : ℚ)) := by
        dsimp only [x]; rw [Nat.cast_sub hKn]
      rw [hcast]
      linarith
    rw [← Nat.cast_one, ← Nat.cast_add] at hstep
    have hfl_lt : ⌊x⌋₊ < ⌊ZMod.avgNonzeroLeeWeight p * ((n - K + 1 : ℕ) : ℚ)⌋₊ :=
      Nat.lt_of_succ_le (Nat.le_floor hstep)
    exact Nat.mul_lt_mul_of_pos_left hfl_lt (pow_pos hp.pos (t - 1))
  exact ⟨hstrict, fun hreg ↦ (mldrMaxLeeMinDist_le_main_not_mds ht hreg).trans_lt hstrict⟩

/-- Whenever `1 ≤ t`, `2 ≤ K`, `K + 1 ≤ n`, and `n ≤ p + 1`, the MDS prime-power bound bounds
`mldrMaxLeeMinDist n K p t`, subsumes the general Singleton-defect bound, and strictly improves
upon it whenever `K + 5 ≤ n` (in particular whenever `K + 5 < n`). -/
theorem main_mds_le_and_lt_main_general {n K p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) (hK : 2 ≤ K)
    (hKn : K + 1 ≤ n) (hnp : n ≤ p + 1) :
    mldrMaxLeeMinDist n K p t ≤
        p ^ (t - 1) *
          ⌊ZMod.avgNonzeroLeeWeight p * ((n - K + 1 : ℕ) : ℚ) *
            (((p : ℚ) - 1) / (p : ℚ)) + 1⌋₊ ∧
      p ^ (t - 1) *
          ⌊ZMod.avgNonzeroLeeWeight p * ((n - K + 1 : ℕ) : ℚ) *
            (((p : ℚ) - 1) / (p : ℚ)) + 1⌋₊ ≤
        p ^ (t - 1) *
          ⌊ZMod.avgNonzeroLeeWeight p *
            ((n - K + 1 - (n - K + 1) / (p + 1) : ℕ) : ℚ)⌋₊ ∧
      (K + 5 ≤ n →
        p ^ (t - 1) *
            ⌊ZMod.avgNonzeroLeeWeight p * ((n - K + 1 : ℕ) : ℚ) *
              (((p : ℚ) - 1) / (p : ℚ)) + 1⌋₊ <
          p ^ (t - 1) *
            ⌊ZMod.avgNonzeroLeeWeight p *
              ((n - K + 1 - (n - K + 1) / (p + 1) : ℕ) : ℚ)⌋₊) := by
  have hp : p.Prime := Fact.out
  refine ⟨mldrMaxLeeMinDist_le_main_mds ht (Nat.succ_le_succ hK) hKn hnp, ?_⟩
  have hdiv : (n - K + 1) / (p + 1) = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv, Nat.sub_zero, floor_mds_arg_add_one_eq]
  refine ⟨Nat.mul_le_mul_left _ ?_, fun h5 ↦ Nat.mul_lt_mul_of_pos_left ?_ (pow_pos hp.pos _)⟩
  · by_cases hint : ∃ M : ℤ, ZMod.avgNonzeroLeeWeight p * ((n - K + 1 : ℕ) : ℚ) = M
    · exact prime_mds_bound_le_chiang_wolf_of_isInt hint
    · push Not at hint
      exact prime_mds_bound_le_chiang_wolf_of_not_int hKn hint
  · by_cases hint : ∃ M : ℤ, ZMod.avgNonzeroLeeWeight p * ((n - K + 1 : ℕ) : ℚ) = M
    · exact prime_mds_bound_lt_chiang_wolf_of_isInt (by omega) hint
    · push Not at hint
      exact prime_mds_bound_lt_chiang_wolf_of_not_int h5 hint

/-- The $2 \times 5$ generator matrix over `ZMod (5 ^ 2)` obtained by scaling `example525Gen` by
$5^{2 - 1} = 5$, generating a non-free `[5, 2]` MDR and MLDR code of minimum Lee distance `25`. -/
def example5225Gen : Matrix (Fin 2) (Fin 5) (ZMod (5 ^ 2)) :=
  (5 : ZMod (5 ^ 2)) • Matrix.of ![![0, 1, 2, 2, 1], ![2, 1, 4, 1, 4]]

/-- Definitional formula for `example5225Gen`. -/
theorem example5225Gen_def :
    example5225Gen =
      (5 : ZMod (5 ^ 2)) • Matrix.of ![![0, 1, 2, 2, 1], ![2, 1, 4, 1, 4]] := by rfl

/-- Entrywise formula for `example5225Gen`. -/
@[simp]
theorem example5225Gen_apply (r : Fin 2) (j : Fin 5) :
    example5225Gen r j =
      (5 : ZMod (5 ^ 2)) *
        (![![0, 1, 2, 2, 1], ![2, 1, 4, 1, 4]] : Fin 2 → Fin 5 → ZMod (5 ^ 2)) r j := by
  rw [example5225Gen_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- Non-degenerate $t = 2$ prime-power MLDR tightness witness (`n = 5, K = 2, p = 5, t = 2`):
the linear code over `ZMod (5 ^ 2)` generated by `example5225Gen` has `5`-rank `2`, minimum
Hamming distance `4`, is MDR, is not free (`Nat.card = 25`), has minimum Lee distance `25`,
attains `mldrMaxLeeMinDist 5 2 5 2 = 25` as well as equality in `mldrMaxLeeMinDist_le_main_mds`,
and is MLDR. -/
theorem example5225_mldr_witness :
    let C : LinearCode (ZMod (5 ^ 2)) (Fin 5) := LinearMap.range example5225Gen.vecMulLinear
    AddCommGroup.pRank C 5 = 2 ∧
      Set.hammingMinDist (C : Set (Fin 5 → ZMod (5 ^ 2))) = 4 ∧
      C.IsMDR ∧
      ¬ IsFreeLinearCode C ∧
      Set.leeMinDist (C : Set (Fin 5 → ZMod (5 ^ 2))) = 25 ∧
      mldrMaxLeeMinDist 5 2 5 2 = 25 ∧
      mldrMaxLeeMinDist 5 2 5 2 =
        5 ^ (2 - 1) *
          ⌊ZMod.avgNonzeroLeeWeight 5 * ((5 - 2 + 1 : ℕ) : ℚ) *
            (((5 : ℚ) - 1) / (5 : ℚ)) + 1⌋₊ ∧
      IsMLDR C := by
  have hp5 : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  let ht2 : 1 ≤ 2 := by omega
  let C : LinearCode (ZMod (5 ^ 2)) (Fin 5) := LinearMap.range example5225Gen.vecMulLinear
  have hG_entry : ∀ r : Fin 2, ∀ j : Fin 5,
      example5225Gen r j = ZMod.primePowMulHom 5 2 ht2 (example525Gen r j) := by
    intro r j
    rw [example5225Gen_apply, ZMod.primePowMulHom_apply, example525Gen_apply]
    fin_cases r <;> fin_cases j <;> decide
  have hrange : C = liftPrimeCode ht2 example525Gen.generatedBy :=
    range_vecMulLinear_eq_liftPrimeCode ht2 example525Gen example5225Gen hG_entry
  obtain ⟨hdim, hham0, hmds0, hlee0, _, _, _, _⟩ := example525_code_properties
  have hrank : AddCommGroup.pRank C 5 = 2 := by
    rw [hrange, pRank_liftPrimeCode ht2, hdim]
  have hham : Set.hammingMinDist (C : Set (Fin 5 → ZMod (5 ^ 2))) = 4 := by
    rw [← LinearCode.hammingMinDist_socleCode ht2 (by omega) C, hrange,
      socleCode_liftPrimeCode ht2, hham0]
  have hmdr : C.IsMDR := by
    rw [LinearCode.isMDR_iff_isMDS_socleCode ht2, hrange, socleCode_liftPrimeCode ht2]
    exact hmds0
  have hnot_free : ¬ IsFreeLinearCode C := by
    rw [isFreeLinearCode_iff_natCard_eq ht2, hrank]
    have hsoc_eq : C.socle = C := by
      rw [hrange]
      exact socle_liftPrimeCode ht2 example525Gen.generatedBy
    have hcard_C : Nat.card C = 25 := by
      calc Nat.card C
          = Nat.card C.socle := by rw [hsoc_eq]
        _ = Nat.card (AddSubgroup.torsionBy C (5 : ℤ)) :=
            Nat.card_congr C.socleAddEquivTorsionBy.toEquiv
        _ = 5 ^ AddCommGroup.pRank C 5 :=
            AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp5
        _ = 25 := by rw [hrank]; norm_num
    rw [hcard_C]
    decide
  have hlee : Set.leeMinDist (C : Set (Fin 5 → ZMod (5 ^ 2))) = 25 := by
    rw [hrange, leeMinDist_liftPrimeCode ht2, hlee0]
    norm_num
  have hbound_val :
      5 ^ (2 - 1) *
          ⌊ZMod.avgNonzeroLeeWeight 5 * ((5 - 2 + 1 : ℕ) : ℚ) *
            (((5 : ℚ) - 1) / (5 : ℚ)) + 1⌋₊ = 25 := by
    rw [ZMod.avgNonzeroLeeWeight_five]
    have hfl :
        ⌊(3 : ℚ) / 2 * ((5 - 2 + 1 : ℕ) : ℚ) * (((5 : ℚ) - 1) / (5 : ℚ)) + 1⌋₊ = 5 :=
      (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    rw [hfl]
    norm_num
  have hmldr : mldrMaxLeeMinDist 5 2 5 2 = 25 := by
    apply le_antisymm
    · exact (mldrMaxLeeMinDist_le_main_mds (n := 5) (K := 2) (p := 5) ht2 le_rfl
        (by omega) (by omega)).trans_eq hbound_val
    · have hlo := leeMinDist_le_mldrMaxLeeMinDist C
      rwa [Fintype.card_fin, hrank, hlee] at hlo
  have hisMLDR : IsMLDR C := by
    rw [isMLDR_def, Fintype.card_fin, hrank, hlee, hmldr]
    refine ⟨?_, rfl⟩
    intro hbot
    rw [hbot, leeMinDist_bot_linearCode] at hlee
    omega
  exact ⟨hrank, hham, hmdr, hnot_free, hlee, hmldr, hmldr.trans hbound_val.symm, hisMLDR⟩

/-! ### 5. Socle MDR/MDS Equivalence and Lee-Distance Criterion for MDR Codes -/

/-- A linear code `C ≤ ι → ZMod (p ^ t)` (`p` prime, `1 ≤ t`) is MDR if and only if its socle
code `C.socleCode ht ≤ ι → ZMod p` is MDS (with dimension equal to `AddCommGroup.pRank C p`). -/
theorem isMDR_iff_isMDS_socleCode_paper {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) {ι : Type*}
    [Fintype ι] (C : LinearCode (ZMod (p ^ t)) ι) :
    C.IsMDR ↔ IsMDS (C.socleCode ht) :=
  LinearCode.isMDR_iff_isMDS_socleCode ht C

/-- Companion parameter identity for `C.socleCode ht`: its `ZMod p`-dimension equals
`AddCommGroup.pRank C p` and its minimum Hamming distance equals that of `C`. -/
theorem socleCode_finrank_and_hammingMinDist {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) {ι : Type*}
    [Fintype ι] (C : LinearCode (ZMod (p ^ t)) ι) :
    Module.finrank (ZMod p) (C.socleCode ht) = AddCommGroup.pRank C p ∧
      (C.socleCode ht : Set (ι → ZMod p)).hammingMinDist =
        (C : Set (ι → ZMod (p ^ t))).hammingMinDist := by
  have hp : p.Prime := Fact.out
  exact ⟨(LinearCode.pRank_eq_finrank_socleCode ht C).symm,
    LinearCode.hammingMinDist_socleCode ht hp.ne_zero C⟩

/-- If a linear code `C ≤ ι → ZMod (p ^ t)` (`p` prime, `1 ≤ t`) satisfies
`p ^ (t - 1) * μ_p * (n - K) < Set.leeMinDist C`, then `C` is MDR; in particular, if `C` is also a
free linear code, then `C` achieves the classical Singleton cardinality equality
`Nat.card C = (p ^ t) ^ (n - hammingMinDist C + 1)`. -/
theorem isMDR_of_pow_mul_avgNonzeroLeeWeight_lt_leeMinDist {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod (p ^ t)) ι}
    (h : ((p ^ (t - 1) : ℕ) : ℚ) * ZMod.avgNonzeroLeeWeight p *
        ((Fintype.card ι : ℚ) - (AddCommGroup.pRank C p : ℚ)) <
      (Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) : ℚ)) :
    C.IsMDR ∧
      (IsFreeLinearCode C →
        Nat.card C =
          (p ^ t) ^ (Fintype.card ι - (C : Set (ι → ZMod (p ^ t))).hammingMinDist + 1)) := by
  have hp : p.Prime := Fact.out
  have hrank_le : AddCommGroup.pRank C p ≤ Fintype.card ι := LinearCode.pRank_le_card C
  have hsub_eq : (Fintype.card ι : ℚ) - (AddCommGroup.pRank C p : ℚ) =
      ((Fintype.card ι - Module.finrank (ZMod p) (C.socleCode ht) : ℕ) : ℚ) := by
    rw [← LinearCode.pRank_eq_finrank_socleCode ht C, Nat.cast_sub hrank_le]
  have hsoc_le : (Set.leeMinDist (C : Set (ι → ZMod (p ^ t))) : ℚ) ≤
      ((p ^ (t - 1) : ℕ) : ℚ) * (Set.leeMinDist (C.socleCode ht : Set (ι → ZMod p)) : ℚ) := by
    exact_mod_cast leeMinDist_le_pow_sub_one_mul_socleCode ht C
  have hpow_pos : (0 : ℚ) < ((p ^ (t - 1) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (pow_pos hp.pos (t - 1))
  have hlt_soc : ZMod.avgNonzeroLeeWeight p *
      ((Fintype.card ι - Module.finrank (ZMod p) (C.socleCode ht) : ℕ) : ℚ) <
      (Set.leeMinDist (C.socleCode ht : Set (ι → ZMod p)) : ℚ) := by
    rw [hsub_eq, mul_assoc] at h
    exact lt_of_mul_lt_mul_left (h.trans_le hsoc_le) hpow_pos.le
  have hfl_lt :
      ⌊ZMod.avgNonzeroLeeWeight p *
          ((Fintype.card ι - Module.finrank (ZMod p) (C.socleCode ht) : ℕ) : ℚ)⌋₊ <
        Set.leeMinDist (C.socleCode ht : Set (ι → ZMod p)) := by
    by_contra hge
    push Not at hge
    have hnn : (0 : ℚ) ≤ ZMod.avgNonzeroLeeWeight p *
        ((Fintype.card ι - Module.finrank (ZMod p) (C.socleCode ht) : ℕ) : ℚ) :=
      mul_nonneg (ZMod.avgNonzeroLeeWeight_pos hp.two_le).le (Nat.cast_nonneg _)
    have hle_q : (Set.leeMinDist (C.socleCode ht : Set (ι → ZMod p)) : ℚ) ≤
        ZMod.avgNonzeroLeeWeight p *
          ((Fintype.card ι - Module.finrank (ZMod p) (C.socleCode ht) : ℕ) : ℚ) :=
      (Nat.cast_le.mpr hge).trans (Nat.floor_le hnn)
    exact hlt_soc.not_ge hle_q
  have hmds : IsMDS (C.socleCode ht) := (isMDS_of_floor_lt_leeMinDist hfl_lt).1
  have hmdr : C.IsMDR := (LinearCode.isMDR_iff_isMDS_socleCode ht C).mpr hmds
  refine ⟨hmdr, fun hfree ↦ ?_⟩
  have hcard := (isFreeLinearCode_iff_natCard_eq ht C).mp hfree
  exact (LinearCode.isMDR_iff_natCard_eq_of_isFree ht hcard).mp hmdr

/-! ### 6. Section 3.3: Linear and MLDR Codes Over $\mathbb{Z}_{2^t}$ -/

/-- Three-branch classification of MDR linear codes over `ZMod (2 ^ t)` (`1 ≤ t`): every MDR code
`C ≤ ι → ZMod (2 ^ t)` of `2`-rank `K` and length `n = Fintype.card ι` satisfies either
(1) `K = 1` and `Set.leeMinDist C ≤ n * 2 ^ (t - 1)`,
(2) `1 < K`, `n = K`, and `Set.leeMinDist C ≤ 2 ^ (t - 1)`, or
(3) `n = K + 1` and `Set.leeMinDist C ≤ 2 ^ t`. -/
theorem mdr_two_pow_cases {t : ℕ} (ht : 1 ≤ t) {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod (2 ^ t)) ι} (hmdr : C.IsMDR) :
    (AddCommGroup.pRank C 2 = 1 ∧
      Set.leeMinDist (C : Set (ι → ZMod (2 ^ t))) ≤ Fintype.card ι * 2 ^ (t - 1)) ∨
    (1 < AddCommGroup.pRank C 2 ∧ Fintype.card ι = AddCommGroup.pRank C 2 ∧
      Set.leeMinDist (C : Set (ι → ZMod (2 ^ t))) ≤ 2 ^ (t - 1)) ∨
    (Fintype.card ι = AddCommGroup.pRank C 2 + 1 ∧
      Set.leeMinDist (C : Set (ι → ZMod (2 ^ t))) ≤ 2 ^ t) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S := C.socleCode ht
  have hmds : IsMDS S := (LinearCode.isMDR_iff_isMDS_socleCode ht C).mp hmdr
  have hrank_eq : AddCommGroup.pRank C 2 = Module.finrank (ZMod 2) S :=
    LinearCode.pRank_eq_finrank_socleCode ht C
  have hrank_pos : 1 ≤ AddCommGroup.pRank C 2 := by
    have hne : AddCommGroup.pRank C 2 ≠ 0 :=
      fun h0 ↦ hmdr.ne_bot ((LinearCode.pRank_eq_zero_iff C).mpr h0)
    omega
  have hrank_le : AddCommGroup.pRank C 2 ≤ Fintype.card ι := LinearCode.pRank_le_card C
  have hlee_le : Set.leeMinDist (C : Set (ι → ZMod (2 ^ t))) ≤
      2 ^ (t - 1) * (Fintype.card ι - AddCommGroup.pRank C 2 + 1) := by
    have hsoc := leeMinDist_le_pow_sub_one_mul_socleCode ht C
    rw [Set.leeMinDist_eq_hammingMinDist_of_le_three (Or.inl rfl), hmds.hammingMinDist_eq,
      ← hrank_eq] at hsoc
    exact hsoc
  rcases binary_mds_cases hmds with h1 | heq | hsucc
  · rw [← hrank_eq] at h1
    refine Or.inl ⟨h1, hlee_le.trans ?_⟩
    have hcard_pos : 1 ≤ Fintype.card ι := h1 ▸ hrank_le
    rw [h1, Nat.sub_add_cancel hcard_pos, mul_comm]
  · rw [← hrank_eq] at heq
    by_cases hk1 : AddCommGroup.pRank C 2 = 1
    · refine Or.inl ⟨hk1, hlee_le.trans ?_⟩
      rw [heq, hk1]
      omega
    · refine Or.inr (Or.inl ⟨by omega, heq, hlee_le.trans ?_⟩)
      rw [heq, Nat.sub_self, zero_add, mul_one]
  · rw [← hrank_eq] at hsucc
    refine Or.inr (Or.inr ⟨hsucc, hlee_le.trans ?_⟩)
    have hsub2 : Fintype.card ι - AddCommGroup.pRank C 2 + 1 = 2 := by omega
    rw [hsub2, ← pow_succ, Nat.sub_add_cancel ht]

/-- Upper bound on $\Phi(n, K, 2^t)$ for rank `2 ≤ K` and block length `K + 1 < n` (`1 ≤ t`):
`mldrMaxLeeMinDist n K 2 t ≤ 2 ^ (t - 1) * (n - K)`. -/
theorem mldrMaxLeeMinDist_two_pow_le {n K t : ℕ} (ht : 1 ≤ t) (hK : 2 ≤ K) (hn : K + 1 < n) :
    mldrMaxLeeMinDist n K 2 t ≤ 2 ^ (t - 1) * (n - K) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hrank, hdist⟩ :=
    exists_linearCode_leeMinDist_eq_mldrMaxLeeMinDist (n := n) (K := K) Nat.prime_two ht
      (by omega)
  by_contra hgt
  push Not at hgt
  have hlt_q : ((2 ^ (t - 1) : ℕ) : ℚ) * ZMod.avgNonzeroLeeWeight 2 *
      ((Fintype.card (Fin n) : ℚ) - (AddCommGroup.pRank C 2 : ℚ)) <
      (Set.leeMinDist (C : Set (Fin n → ZMod (2 ^ t))) : ℚ) := by
    rw [ZMod.avgNonzeroLeeWeight_two, mul_one, Fintype.card_fin, hrank, hdist,
      ← Nat.cast_sub (show K ≤ n by omega)]
    exact_mod_cast hgt
  have hmdr : C.IsMDR := (isMDR_of_pow_mul_avgNonzeroLeeWeight_lt_leeMinDist ht hlt_q).1
  rcases mdr_two_pow_cases ht hmdr with ⟨h1, -⟩ | ⟨-, heq, -⟩ | ⟨hsucc, -⟩
  · omega
  · rw [Fintype.card_fin, hrank] at heq
    omega
  · rw [Fintype.card_fin, hrank] at hsucc
    omega

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

/-- Exact rank-one formula over `ZMod (2 ^ t)`: for `1 ≤ t` and `1 ≤ n`,
`mldrMaxLeeMinDist n 1 2 t = 2 ^ (t - 1) * n`, attained by the scaled repetition code spanned by
`fun _ : Fin n ↦ (2 : ZMod (2 ^ t)) ^ (t - 1)`. -/
theorem mldrMaxLeeMinDist_two_pow_rank_one {n t : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    mldrMaxLeeMinDist n 1 2 t = 2 ^ (t - 1) * n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (2 : ℕ) := ⟨by omega⟩
  let v₀ : Fin n → ZMod 2 := fun _ ↦ 1
  let D : LinearCode (ZMod 2) (Fin n) := Submodule.span (ZMod 2) {v₀}
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hn⟩)
  have hdim : Module.finrank (ZMod 2) D = 1 := finrank_span_singleton hv₀_ne
  have hv₀_mem : v₀ ∈ D := Submodule.subset_span (Set.mem_singleton v₀)
  have hD_ne : D ≠ ⊥ := fun hbot ↦ hv₀_ne ((Submodule.mem_bot _).mp (hbot ▸ hv₀_mem))
  have hv₀_norm : leeNorm v₀ = n := by
    rw [leeNorm_def]
    simp [v₀, ZMod.leeWeight_one (by omega : 2 ≤ 2)]
  have hlee_D : Set.leeMinDist (D : Set (Fin n → ZMod 2)) = n := by
    apply le_antisymm
    · exact (Set.leeMinDist_le_leeNorm D.zero_mem hv₀_mem hv₀_ne).trans_eq hv₀_norm
    · rw [show (D : Set (Fin n → ZMod 2)) = (D.toAddSubgroup : Set _) from rfl,
        Set.le_leeMinDist_iff_leeNorm (toAddSubgroup_ne_bot_of_ne_bot hD_ne)]
      intro u hu hu0
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · exact absurd (zero_smul _ v₀) hu0
      · rw [one_smul, hv₀_norm]
  let R : LinearCode (ZMod (2 ^ t)) (Fin n) :=
    Submodule.span (ZMod (2 ^ t)) {fun _ : Fin n ↦ (2 : ZMod (2 ^ t)) ^ (t - 1)}
  have hR_eq : R = liftPrimeCode ht D := by
    let v : Fin n → ZMod (2 ^ t) := fun _ ↦ (2 : ZMod (2 ^ t)) ^ (t - 1)
    have hv_emb : primePowWordEmbed 2 t ht (Fin n) v₀ = v := by
      ext i
      rw [primePowWordEmbed_apply]
      simp [v₀, v, zmod_cast_one_primePow (p := 2) (t := t)]
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, liftPrimeCode, AddSubgroup.mem_toZModSubmodule,
        AddSubgroup.mem_map]
      exact ⟨v₀, hv₀_mem, hv_emb⟩
    · intro y hy
      rw [liftPrimeCode, AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_map] at hy
      obtain ⟨u, hu, rfl⟩ := hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · rw [zero_smul, map_zero]
        exact R.zero_mem
      · rw [one_smul, hv_emb]
        exact Submodule.subset_span (Set.mem_singleton v)
  have hrank_R : AddCommGroup.pRank R 2 = 1 := by
    rw [hR_eq, pRank_liftPrimeCode ht, hdim]
  have hlee_R : Set.leeMinDist (R : Set (Fin n → ZMod (2 ^ t))) = 2 ^ (t - 1) * n := by
    rw [hR_eq, leeMinDist_liftPrimeCode ht, hlee_D]
  apply le_antisymm
  · have hub1 : mldrMaxLeeMinDist n 1 2 1 ≤ n := by
      have hq := mldrMaxLeeMinDist_rank_one_le (p := 2) hn
      rw [ZMod.avgNonzeroLeeWeight_two, mul_one] at hq
      exact_mod_cast hq
    exact (mldrMaxLeeMinDist_le_pow_sub_one_mul_one ht).trans (Nat.mul_le_mul_left _ hub1)
  · have hlo := leeMinDist_le_mldrMaxLeeMinDist R
    rwa [Fintype.card_fin, hrank_R, hlee_R] at hlo

/-- Rank-one failure of the unguarded $2^{t - 1}(n - K)$ bound over `ZMod (2 ^ t)`: for every
`1 ≤ t` and `1 + 1 < n`, `2 ^ (t - 1) * (n - 1) < mldrMaxLeeMinDist n 1 2 t`. -/
theorem not_mldr_two_pow_bound_at_rank_one {n t : ℕ} (ht : 1 ≤ t) (hn : 1 + 1 < n) :
    2 ^ (t - 1) * (n - 1) < mldrMaxLeeMinDist n 1 2 t := by
  rw [mldrMaxLeeMinDist_two_pow_rank_one ht (by omega)]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) (t - 1))

/-- Concrete specialization at `(n, K, p, t) = (3, 1, 2, 2)` (`ZMod 4`):
`2 ^ (2 - 1) * (3 - 1) = 4 < 6 = mldrMaxLeeMinDist 3 1 2 2`. -/
theorem not_mldr_two_pow_bound_three_one_two :
    2 ^ (2 - 1) * (3 - 1) < mldrMaxLeeMinDist 3 1 2 2 :=
  not_mldr_two_pow_bound_at_rank_one (by omega) (by omega)

end Papers.arxiv_2408_11107
