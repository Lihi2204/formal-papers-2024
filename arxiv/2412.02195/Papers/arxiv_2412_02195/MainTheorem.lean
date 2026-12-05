module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingzhong Xu, "On Oliver's $p$-group
   conjecture for Sylow subgroups of unitary groups", arXiv:2412.02195 (v1),
   https://arxiv.org/abs/2412.02195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.OliverSubgroup
public import Papers.arxiv_2412_02195.CoprimeSylow
public import Papers.arxiv_2412_02195.EvenUnitarySylow
public import Papers.arxiv_2412_02195.FlipTranspose
public import Papers.arxiv_2412_02195.OddUnitaryOliver
public import Papers.arxiv_2412_02195.OddUnitarySylow

/-!
# Main Theorem: Oliver's $p$-Group Conjecture for Sylow Subgroups of Unitary Groups

This module combines the defining-characteristic and coprime-characteristic analyses to prove the
main result (Theorem 1.2) of Xingzhong Xu, *On Oliver's $p$-group conjecture for Sylow subgroups of
unitary groups* (`arXiv:2412.02195v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main Results

* `Papers.arxiv_2412_02195.oliverSubgroup_evenUnitary_sylow_eq_top` and
  `Papers.arxiv_2412_02195.thompsonSubgroup_le_oliverSubgroup_evenUnitary_sylow`: transport of
  Theorem 3.5 to any Sylow $p$-subgroup of $\mathrm{U}_{2m}(\mathbb{F}_q)$ in defining
  characteristic $q = p^f$.
* `Papers.arxiv_2412_02195.thompsonSubgroup_le_oliverSubgroup_sylow_unitaryGroup`
  (**Theorem 1.2**): for every $n \in \mathbb{N}$, every prime $p \ge 5$, every prime power
  $q = p_0^f$ ($f \ne 0$), and every Sylow $p$-subgroup $S$ of
  `Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2))`,
  `Subgroup.thompsonSubgroup p S ≤ Subgroup.oliverSubgroup p S`.
* `Papers.arxiv_2412_02195.thompsonSubgroup_le_oliverSubgroup_sylow_unitarySubgroup`: Theorem 1.2
  for Sylow $p$-subgroups of the matrix subgroup
  `unitarySubgroup (Matrix.GeneralLinearGroup (Fin n) (GaloisField p₀ (f * 2)))`.
-/

public section

namespace Papers.arxiv_2412_02195

open scoped Papers.arxiv_2412_02195

section MainTheorem

/-- **Theorem 3.5 (Sylow $p$-subgroup form)**: for $p \ge 5$ and $q = p^f$ ($f \ne 0$), every
Sylow $p$-subgroup $S$ of $\mathrm{U}_{2m}(\mathbb{F}_q)$ satisfies $\mathfrak{X}(S) = S$. -/
theorem oliverSubgroup_evenUnitary_sylow_eq_top (m p f : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hf : f ≠ 0)
    (S : Sylow p (Matrix.unitaryGroup (Fin (2 * m)) (GaloisField p (f * 2)))) :
    Subgroup.oliverSubgroup p S = ⊤ := by
  obtain ⟨e⟩ := nonempty_evenLowerUnitriangularUnitary_mulEquiv_sylow m p f hf S
  rw [← Subgroup.map_equiv_oliverSubgroup p e,
    oliverSubgroup_evenLowerUnitriangularUnitary_eq_top m p f hp5 hf,
    Subgroup.map_top_of_surjective _ e.surjective]

/-- **Theorem 3.5 (Oliver's conjecture for Sylow $p$-subgroups of $\mathrm{U}_{2m}$)**: for
$p \ge 5$ and $q = p^f$ ($f \ne 0$), every Sylow $p$-subgroup $S$ of $\mathrm{U}_{2m}(\mathbb{F}_q)$
satisfies $J(S) \le \mathfrak{X}(S)$. -/
theorem thompsonSubgroup_le_oliverSubgroup_evenUnitary_sylow (m p f : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hf : f ≠ 0)
    (S : Sylow p (Matrix.unitaryGroup (Fin (2 * m)) (GaloisField p (f * 2)))) :
    Subgroup.thompsonSubgroup p S ≤ Subgroup.oliverSubgroup p S := by
  rw [oliverSubgroup_evenUnitary_sylow_eq_top m p f hp5 hf S]
  exact le_top

/-- **Theorem 1.2 (Main Theorem)**: for every $n \in \mathbb{N}$, every prime $p \ge 5$,
every prime power $q = p_0^f$ ($f \ne 0$), and every Sylow $p$-subgroup $S$ of the finite
unitary group $\mathrm{U}_n(\mathbb{F}_q)$, Oliver's $p$-group conjecture holds:
$$J(S) \le \mathfrak{X}(S).$$ -/
theorem thompsonSubgroup_le_oliverSubgroup_sylow_unitaryGroup
    (n p p₀ f : ℕ) [Fact p.Prime] [Fact p₀.Prime] (hp5 : 5 ≤ p) (hf : f ≠ 0)
    (S : Sylow p (Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2)))) :
    Subgroup.thompsonSubgroup p S ≤ Subgroup.oliverSubgroup p S := by
  by_cases hpp₀ : p = p₀
  · subst hpp₀
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hn : n = 2 * m := by omega
      subst hn
      exact thompsonSubgroup_le_oliverSubgroup_evenUnitary_sylow m p f hp5 hf S
    · subst hm
      exact thompsonSubgroup_le_oliverSubgroup_oddUnitary_sylow m p f hp5 hf S
  · exact thompsonSubgroup_le_oliverSubgroup_sylow_unitaryGroup_of_coprime n p p₀ f hp5 hpp₀ hf S

/-- **Theorem 1.2 (General linear subgroup form)**: for every $n \in \mathbb{N}$, every prime
$p \ge 5$, every prime power $q = p_0^f$ ($f \ne 0$), and every Sylow $p$-subgroup $S$ of the
unitary subgroup $\mathrm{U}_n(\mathbb{F}_q) \le \mathrm{GL}_n(\mathbb{F}_{q^2})$,
$J(S) \le \mathfrak{X}(S)$. -/
theorem thompsonSubgroup_le_oliverSubgroup_sylow_unitarySubgroup
    (n p p₀ f : ℕ) [Fact p.Prime] [Fact p₀.Prime] (hp5 : 5 ≤ p) (hf : f ≠ 0)
    (S : Sylow p (unitarySubgroup (Matrix.GeneralLinearGroup (Fin n) (GaloisField p₀ (f * 2))))) :
    Subgroup.thompsonSubgroup p S ≤ Subgroup.oliverSubgroup p S := by
  let G := Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2))
  obtain ⟨e⟩ : Nonempty
      (unitarySubgroup (Matrix.GeneralLinearGroup (Fin n) (GaloisField p₀ (f * 2))) ≃* G) :=
    ⟨unitarySubgroupUnitsEquiv⟩
  let P : Subgroup G := (S : Subgroup _).map e.toMonoidHom
  have hcard : Nat.card P = p ^ (Nat.card G).factorization p := by
    rw [Nat.card_congr
        ((S : Subgroup _).equivMapOfInjective e.toMonoidHom e.injective).toEquiv.symm,
      S.card_eq_multiplicity, Nat.card_congr e.toEquiv]
  let S' : Sylow p G := Sylow.ofCard P hcard
  have φ : S ≃* S' :=
    ((S : Subgroup _).equivMapOfInjective e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr (Sylow.coe_ofCard P hcard).symm)
  have hmain := thompsonSubgroup_le_oliverSubgroup_sylow_unitaryGroup n p p₀ f hp5 hf S'
  rw [← Subgroup.map_equiv_thompsonSubgroup p φ, ← Subgroup.map_equiv_oliverSubgroup p φ] at hmain
  exact (Subgroup.map_le_map_iff_of_injective φ.injective).mp hmain

end MainTheorem

section NonVacuity

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem witness_even_defining_char :
    ∃ S : Sylow 5 (Matrix.unitaryGroup (Fin 4) (GaloisField 5 (1 * 2))),
      Subgroup.thompsonSubgroup 5 S ≤ Subgroup.oliverSubgroup 5 S := by
  obtain ⟨S⟩ :=
    (inferInstance : Nonempty (Sylow 5 (Matrix.unitaryGroup (Fin 4) (GaloisField 5 (1 * 2)))))
  exact ⟨S, thompsonSubgroup_le_oliverSubgroup_sylow_unitaryGroup 4 5 5 1 (by decide) one_ne_zero S⟩

private theorem witness_odd_defining_char :
    ∃ S : Sylow 5 (Matrix.unitaryGroup (Fin 3) (GaloisField 5 (1 * 2))),
      Subgroup.thompsonSubgroup 5 S ≤ Subgroup.oliverSubgroup 5 S := by
  obtain ⟨S⟩ :=
    (inferInstance : Nonempty (Sylow 5 (Matrix.unitaryGroup (Fin 3) (GaloisField 5 (1 * 2)))))
  exact ⟨S, thompsonSubgroup_le_oliverSubgroup_sylow_unitaryGroup 3 5 5 1 (by decide) one_ne_zero S⟩

private theorem witness_coprime_char :
    ∃ S : Sylow 5 (Matrix.unitaryGroup (Fin 2) (GaloisField 2 (1 * 2))),
      Subgroup.thompsonSubgroup 5 S ≤ Subgroup.oliverSubgroup 5 S := by
  obtain ⟨S⟩ :=
    (inferInstance : Nonempty (Sylow 5 (Matrix.unitaryGroup (Fin 2) (GaloisField 2 (1 * 2)))))
  exact ⟨S, thompsonSubgroup_le_oliverSubgroup_sylow_unitaryGroup 2 5 2 1 (by decide) one_ne_zero S⟩

end NonVacuity

end Papers.arxiv_2412_02195
