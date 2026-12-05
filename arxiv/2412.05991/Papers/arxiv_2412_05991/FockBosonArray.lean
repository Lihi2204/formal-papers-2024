module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05991.FockArithmetic
public import Papers.arxiv_2412_05991.SiteOperators
public import Papers.arxiv_2412_05991.CompositeOperators
public import Papers.arxiv_2412_05991.NumberAndSectors
public import Papers.arxiv_2412_05991.SymFockEquivalence

/-!
# Bosonic Fock Space on an Infinite Prime-Indexed Array of Sites

Umbrella module re-exporting the foundational bosonic Fock space over an infinite array of
distinguishable sites indexed by prime numbers (`arXiv:2412.05991v1`, Section 2):

* **Bosonic Fock space and prime-site arithmetic (`Papers.arxiv_2412_05991.FockArithmetic`)**:
  the Hilbert space `BosonFock = ℓ²(ℕ₊, ℂ)`, canonical number-state basis `ket`, prime
  multiplicity `primeExp`, prime-divisor finsets `primeFactorFinset`, total particle count
  `primeOmega`, and factorial weights `factWeight`.
* **Site annihilation and creation operators (`Papers.arxiv_2412_05991.SiteOperators`)**:
  unbounded operators `annihilSite` and `createSite` on `siteDomain`, norm identities, mutual
  adjointness, closedness, and canonical commutation relations (CCR) on basis states.
* **Composite operators (`Papers.arxiv_2412_05991.CompositeOperators`)**:
  multiplicative annihilation and creation operators `annihilNat` and `createNat` indexed by `ℕ₊`,
  semigroup composition, mutual adjointness, closedness, and the non-commutativity witness
  `comm_annihilNat_createNat_ne_delta` showing `[\hat{a}_2, \hat{a}_4^\dagger] |2\rangle \ne 0`.
* **Number operators and $k$-particle sectors (`Papers.arxiv_2412_05991.NumberAndSectors`)**:
  site and total number operators `siteNumberOp` and `totalNumberOp`, self-adjointness, domain
  inclusions, CCR on `totalNumberDomain`, $n$-particle sectors `particleSector`, orthogonal
  projections `sectorProj`, and Hilbert direct-sum decomposition `bosonFockSectorEquiv`.
* **Symmetric Fock equivalence (`Papers.arxiv_2412_05991.SymFockEquivalence`)**:
  coherent vectors `bosonExpVec`, reproducing-kernel inner product `inner_bosonExpVec`,
  totality `dense_span_range_bosonExpVec`, and canonical unitary equivalence
  `bosonFockSymFockEquiv` with `SymmetricFock.SymFock (ℓ²(Primes, ℂ))`.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Section 2 (`\label{section_construction}`,
`\label{BCCR}`–`\label{ell2_hierarchy}`, Remark 1 `\label{inf_tens_pr}`).

## Formalization Notes

None.
-/
