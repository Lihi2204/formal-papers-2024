# An Encryption Algorithm Using a Generalization of the Markovski Algorithm and a System of Orthogonal Operations Based on $T$-Quasigroups (`arXiv:2407.14858v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 of Nadezhda Malyutina, Alexander Popov, and Victor Shcherbacov, *"An encryption algorithm using a generalization of the Markovski algorithm and a system of orthogonal operations based on $T$-quasigroups"* (`arXiv:2407.14858v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An encryption algorithm using a generalization of the Markovski algorithm and a system of orthogonal operations based on $T$-quasigroups*
- **Author(s)**: Nadezhda Malyutina, Alexander Popov, Victor Shcherbacov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2407.14858 (`arXiv:2407.14858v1`); arXiv cs.CR, math.GR (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, table entry, theorem, corollary, cipher algorithm, and worked modular example in `main.tex` (`arXiv:2407.14858v1`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building directly on the shared `Quasigroup`, `Quasigroup.IsBirkhoffEquational`, `Quasigroup.IsMedial`, and `TQuasigroup` carriers in `PaperLib.Algebra.TQuasigroup.Basic` and `PaperLib.Algebra.Loop.Basic`. Informal heuristic security remarks in Section 3 (Remarks 3.1–3.2) and external software notes (`GAP`, `Prover9`, `Pascal ABC`) are non-theorem prose; the algebraic core of Remark 3.1 (affine quasigroups over arbitrary non-abelian groups) is included in `QuasigroupBasics.lean`.

## Module Map

- [`Papers/arxiv_2407_14858.lean`](Papers/arxiv_2407_14858/): top-level module importing all four formalization leaves.
- [`Papers/arxiv_2407_14858/QuasigroupBasics.lean`](Papers/arxiv_2407_14858/QuasigroupBasics.lean): Definitions 1.1–1.11, Table 1 of parastrophe translations (all 36 identities), explicit $T$-quasigroup parastrophe formulas, $n$-ary linear and medial quasigroups, Toyoda's inverse theorem (Theorem 1.3), and affine quasigroups over arbitrary groups (Remark 3.1).
- [`Papers/arxiv_2407_14858/OrthogonalTQuasigroups.lean`](Papers/arxiv_2407_14858/OrthogonalTQuasigroups.lean): orthogonality criteria for finite quasigroups (Theorem 1.1), $T$-quasigroups over arbitrary abelian groups (Theorem 1.2), and prime-order cyclic $T$-quasigroups over $\mathbb{Z}_p$ (Corollary 1.1).
- [`Papers/arxiv_2407_14858/Algorithm1Star.lean`](Papers/arxiv_2407_14858/Algorithm1Star.lean): generalized cipher Algorithm 1* (encryption and decryption with ciphertext-feedback leaders), round-trip invertibility, and specialization to the classical Markovski algorithm.
- [`Papers/arxiv_2407_14858/Example313.lean`](Papers/arxiv_2407_14858/Example313.lean): complete instantiation and step-by-step verification of Example 2.1 over $\mathbb{Z}_{313}$.

## Source Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2407_14858`) |
|:--- |:--- |
| Definitions 1.1–1.2 (`main.tex:63-85`) | `IsOrthogonalBinary`, `orthogonalBinaryPerm`, `IsOrthogonalNAry`, `orthogonalNAryEquivPerm`, `card_orthogonalNAry` |
| Definitions 1.3–1.4 (`main.tex:87-101`) | `IsBinaryQuasigroup`, `ofIsBinaryQuasigroup`, `isBinaryQuasigroup_iff_birkhoff` |
| Definitions 1.5–1.6 & Table 1 (`main.tex:103-140`) | `ParastropheTag`, `parastropheOp`, `parastropheQuasigroup`, `TranslationKind`, `middleMulPerm`, `translationPerm`, `table1_parastrophe_translations` |
| Definitions 1.7–1.8 (`main.tex:141-158`) | `IsNAryQuasigroup`, `isNAryQuasigroup_two_iff`, `NAryIsotopy`, `IsNAryIsotopic`, `IsNAryAutotopy`, `IsQuasiautomorphism`, `IsNAryIsomorphic`, `IsNAryAutomorphism` |
| Definitions 1.9–1.11 (`main.tex:160-191`) | `naryLinearOp`, `isNAryQuasigroup_naryLinearOp`, `IsNAryMedial`, `isNAryMedial_naryLinearOp_of_commute` |
| Theorem 1.1 (`main.tex:199-206`) | `orthogonal_p12_iff_finite`, `orthogonal_p13_iff_finite`, `orthogonal_p23_iff_finite`, `orthogonal_p123_iff_finite`, `orthogonal_p132_iff_finite`, `theorem_1_1` |
| Parastrophe formulas (`main.tex:209-217`) | `tQuasigroup_parastrophe_p12`, `tQuasigroup_parastrophe_p13`, `tQuasigroup_parastrophe_p23`, `tQuasigroup_parastrophe_p123`, `tQuasigroup_parastrophe_p132` |
| Theorem 1.2 (`main.tex:221-228`) | `tQuasigroup_orthogonal_p12_iff`, `tQuasigroup_orthogonal_p13_iff`, `tQuasigroup_orthogonal_p23_iff`, `tQuasigroup_orthogonal_p123_iff`, `tQuasigroup_orthogonal_p132_iff`, `theorem_1_2` |
| Corollary 1.1 (`main.tex:229-232`) | `zmodMulAddEquiv`, `zmodPrimeTQuasigroup`, `corollary_1_1` |
| Theorem 1.3 (`main.tex:241-244`) | `toyoda_inverse_theorem` |
| Algorithm 1* (`main.tex:252-301`) | `Algorithm1StarParams`, `Algorithm1StarParams.stepEncrypt`, `Algorithm1StarParams.stepDecrypt`, `Algorithm1StarParams.encrypt`, `Algorithm1StarParams.decrypt`, `Algorithm1StarParams.decrypt_encrypt`, `Algorithm1StarParams.encrypt_decrypt`, `Algorithm1StarParams.toPerm` |
| Markovski specialization (`main.tex:302-309`) | `Algorithm1StarParams.markovskiParams`, `Algorithm1StarParams.markovskiEncrypt`, `Algorithm1StarParams.markovskiDecrypt`, `Algorithm1StarParams.markovskiDecrypt_encrypt` |
| Example 2.1 (`main.tex:312-641`) | `g1Op`..`g6Op`, `f1Perm`..`f3Perm`, `example313Params`, `example313_step1_encrypt`..`example313_step3_encrypt`, `example313_step1_decrypt`..`example313_step3_decrypt`, `example313_encrypt_eq`, `example313_decrypt_eq` |
| Remark 3.1 (`main.tex:654-660`) | `groupAffineQuasigroup` |
