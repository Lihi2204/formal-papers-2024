module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhixon Macías, "Another Topological Proof
   of the Infinitude of Prime Numbers", arXiv:2402.03356, https://arxiv.org/abs/2402.03356, DOI:
   https://doi.org/10.5281/zenodo.11221653. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03356.CoprimeTopology

/-!
# Singleton Closures in the Coprime Topology (`arxiv-2402.03356`)

Formalizes the characterization of closures of singletons in $\mathbf{X} = (\mathbb{N}_+, \tau)$
in terms of sets of multiples $\mathbf{M}_p = \{m \in \mathbb{N}_+ : p \mid m\}$ from
*Another Topological Proof of the Infinitude of Prime Numbers* (`arXiv:2402.03356`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2402_03356.multiplesOf`: the set of positive integer multiples
  $\mathbf{M}_p = \{m \in \mathbb{N}_+ : p \mid m\}$.
- `Papers.arxiv_2402_03356.closure_singleton_prime`: for a prime $p$,
  $\mathrm{cl}_{\mathbf{X}}(\{p\}) = \mathbf{M}_p$.
- `Papers.arxiv_2402_03356.closure_singleton_eq_iInter_multiples`: for $n > 1$,
  $\mathrm{cl}_{\mathbf{X}}(\{n\}) = \bigcap_{p \text{ prime},\, p \mid n} \mathbf{M}_p$.
- `Papers.arxiv_2402_03356.closure_singleton_one`,
  `Papers.arxiv_2402_03356.one_notMem_closure_singleton`: closure of $\{1\}$ and exclusion of $1$
  from $\mathrm{cl}_{\mathbf{X}}(\{n\})$ for $n > 1$.

## Source correspondence

- `main.tex:120-123` (Equation `(1)`, and definition
  of $\mathbf{M}_p$).
- `main.tex:127-132` (Lemma `\label{lm1}`:
  $\mathbf{cl}_{\mathbf{X}}(\{p\}) = \mathbf{M}_p$ for prime $p$).
- `main.tex:133-139` (Theorem establishing Equation `(1)`).
- `main.tex:140-142` (Remark on $\mathbf{cl}_{\mathbf{X}}(\{1\})$
  and $1 \notin \mathbf{cl}_{\mathbf{X}}(\{n\})$ for $n > 1$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_03356

open Set Topology

/-- The set of positive integer multiples of `p : ℕ+`, denoted $\mathbf{M}_p$ in the paper. -/
def multiplesOf (p : ℕ+) : Set ℕ+ :=
  {m : ℕ+ | p ∣ m}

theorem multiplesOf_def (p : ℕ+) : multiplesOf p = {m : ℕ+ | p ∣ m} :=
  rfl

@[simp]
theorem mem_multiplesOf_iff {p m : ℕ+} : m ∈ multiplesOf p ↔ p ∣ m :=
  Iff.rfl

theorem mem_closure_singleton_coprime_iff {x n : ℕ+} :
    x ∈ closure ({n} : Set ℕ+) ↔ ∀ k : ℕ+, x ∈ sigma k → n ∈ sigma k := by
  rw [mem_closure_iff]
  constructor
  · intro hx k hxk
    obtain ⟨y, hyU, hyn⟩ := hx (sigma k) (isOpen_sigma k) hxk
    rw [mem_singleton_iff] at hyn
    rwa [← hyn]
  · intro h U hU hxU
    rw [isTopologicalBasis_coprimeBasis.isOpen_iff] at hU
    obtain ⟨_, ⟨k, rfl⟩, hxk, hkU⟩ := hU x hxU
    exact ⟨n, hkU (h k hxk), mem_singleton n⟩

/-- Lemma: If $p$ is a prime number, then $\mathbf{cl}_{\mathbf{X}}(\{p\}) =
\mathbf{M}_p$. -/
theorem closure_singleton_prime {p : ℕ+} (hp : p.Prime) :
    closure ({p} : Set ℕ+) = multiplesOf p := by
  ext x
  rw [mem_closure_singleton_coprime_iff, mem_multiplesOf_iff]
  constructor
  · intro hx
    by_contra hndvd
    have hcop : p.Coprime x := by
      rw [← PNat.coprime_coe]
      exact (hp.coprime_iff_not_dvd).mpr (by rwa [PNat.dvd_iff] at hndvd)
    have hp_sigma : p ∈ sigma p := hx p hcop
    rw [mem_sigma_iff, ← PNat.coprime_coe, Nat.coprime_self] at hp_sigma
    exact hp.ne_one (PNat.coe_eq_one_iff.mp hp_sigma)
  · rintro ⟨m, rfl⟩ k hxk
    rw [mem_sigma_iff] at hxk ⊢
    exact (hxk.symm.coprime_dvd_left ⟨m, rfl⟩).symm

/-- Theorem (Equation `(1)`): For every integer $n > 1$,
$\mathbf{cl}_{\mathbf{X}}(\{n\}) = \bigcap_{p \text{ prime},\, p \mid n} \mathbf{M}_p$. -/
theorem closure_singleton_eq_iInter_multiples {n : ℕ+} (_hn : 1 < n) :
    closure ({n} : Set ℕ+) = ⋂ (p : ℕ+) (_ : p.Prime ∧ p ∣ n), multiplesOf p := by
  ext x
  simp only [mem_iInter]
  rw [mem_closure_singleton_coprime_iff]
  constructor
  · intro hx p ⟨hp, hpn⟩
    rw [← closure_singleton_prime hp, mem_closure_singleton_coprime_iff]
    intro k hxk
    have hnk : n ∈ sigma k := hx k hxk
    rw [mem_sigma_iff] at hnk ⊢
    exact (hnk.symm.coprime_dvd_left hpn).symm
  · intro hx k hxk
    rw [mem_sigma_iff, ← PNat.coprime_coe]
    refine Nat.coprime_of_dvd fun q hq hqk hqn ↦ ?_
    let qp : ℕ+ := ⟨q, hq.pos⟩
    have hqp_prime : qp.Prime := hq
    have hqp_dvd : qp ∣ n := PNat.dvd_iff.mpr hqn
    have hmem : x ∈ closure ({qp} : Set ℕ+) := by
      rw [closure_singleton_prime hqp_prime]
      exact hx qp ⟨hqp_prime, hqp_dvd⟩
    rw [mem_closure_singleton_coprime_iff] at hmem
    have hqp_sigma : qp ∈ sigma k := hmem k hxk
    rw [mem_sigma_iff, ← PNat.coprime_coe] at hqp_sigma
    exact hq.coprime_iff_not_dvd.mp hqp_sigma.symm hqk

/-- Remark: $\mathbf{cl}_{\mathbf{X}}(\{1\}) = \mathbb{N}_+$. -/
theorem closure_singleton_one : closure ({(1 : ℕ+)} : Set ℕ+) = univ := by
  ext x
  simp [mem_closure_singleton_coprime_iff]

/-- Remark: For every integer $n > 1$, $1 \notin \mathbf{cl}_{\mathbf{X}}(\{n\})$ since
$1 \in \sigma_n$. -/
theorem one_notMem_closure_singleton {n : ℕ+} (hn : 1 < n) :
    (1 : ℕ+) ∉ closure ({n} : Set ℕ+) := by
  rw [mem_closure_singleton_coprime_iff]
  intro h
  have hn_sigma : n ∈ sigma n := h n (one_mem_sigma n)
  rw [mem_sigma_iff, ← PNat.coprime_coe, Nat.coprime_self] at hn_sigma
  exact hn.ne' (PNat.coe_eq_one_iff.mp hn_sigma)

end Papers.arxiv_2402_03356
