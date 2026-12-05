module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lairez, Aleksandr Storozhenko,
   "Conway's cosmological theorem and automata theory", arXiv:2409.20341,
   https://arxiv.org/abs/2409.20341, DOI: https://doi.org/10.1080/00029890.2025.2549225.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20341.CosmoDFAs1

/-!
# Minimal Cosmological DFAs (Day 6, 7, 8, 9)

Exact minimal DFAs `D_n` (`n ∈ {6, 7, 8, 9}`) for the languages `E_n` of Figure 8
in Section 3.3 of `arXiv:2409.20341`.

## Main definitions

- `cosmoDFA_6`: 592-state minimal DFA for `E_6`.
- `cosmoDFA_7`: 570-state minimal DFA for `E_7`.
- `cosmoDFA_8`: 513-state minimal DFA for `E_8`.
- `cosmoDFA_9`: 430-state minimal DFA for `E_9`.
-/

namespace Papers.arxiv_2409_20341

public section
/-- Exact 592-state minimal DFA `D_6` over `Sym` accepting `E_6` (Figure 8, `n = 6`). -/
@[expose] def cosmoDFA_6 : CompactDFA where
  alphabetSize := 4
  numStates := 592
  start := 0
  deadCode := 1023
  transDepth := 8
  transShift := 2
  transSlotMask := 3
  stateBits := 10
  stateMask := 1023
  transTree :=
    let t0 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff02809fffff02007ffc0601404ffc0300801)
         (.leaf 0xfffffffe16fffff857fffffffffe14fffffffda1))
        (.node (.leaf 0xfffff4ebfffffffffc340213940bfffffff4e3ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff2ebffffcb9ffffffffff2e3ffffcb72d8b5) (.leaf 0))
        (.node (.leaf 0xfffff38071fffff6b88ffffff6b7fffffff36dac) (.leaf 0)))
    let t1 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff1ac6afffff1a468fffff19c66fffffffc65)
         (.leaf 0xfffffffe49fffff92076fffff65ffffffff0aa47))
        (.node (.leaf 0xfffffffd7902178023ffffcb92f3fffffffffd77) (.leaf 0)))
       (.node
        (.node (.leaf 0xffcfc3effffffff0cffffffffffcfaffcf9fffff) (.leaf 0))
        (.node (.leaf 0xfffff79ffffffff79bff021e5023fffffffffde4) (.leaf 0)))
    let t2 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc3efffff0f7fffffff0f3fffffff0ec3a)
         (.leaf 0xfffff8b3fffffffffe2bffd1c76bfffffffffdd7))
        (.node (.leaf 0xfffff1495bfffff56bfffffff0a7ffffd59213ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffc35fffff36cdaffc63367fffffff363ff) (.leaf 0))
        (.node (.leaf 0xfffffffdccfffff72d97fffff7288ffffffffdc9) (.leaf 0)))
    let t3 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff263fffffffffc97fffff25bfffffffffc95) (.leaf 0))
        (.node (.leaf 0xfffff66197fffff15fffffd96ffffffffff657ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd20fffff47ffffffff47bfffffffffd1d) (.leaf 0))
        (.node (.leaf 0xffc9a2f3ffffe00ffdfffffff7fbffffdfd7f1fb) (.leaf 0)))
    let t4 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc22ffc21083ffffc1f07bfffffff077ff)
         (.leaf 0xfffff883fffffff87c23fffff39034fffff659b4))
        (.node (.leaf 0xfffff3cd3efffffffd49fffff523fffffff393ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff324c8fffffffcc7fffffffcc6fffff317ff) (.leaf 0))
        (.node (.leaf 0xfffff6f3fffffffffdbbffc79ffdbafffff20db9) (.leaf 0)))
    let t5 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff20c82fffff207ff020801fffffffff1fbff) (.leaf 0))
        (.node (.leaf 0xfffff22cfefffff6248ffffffffd88fffffffd87) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff437fffffffffd0cfffffffd0bfffff42bff) (.leaf 0))
        (.node (.leaf 0xfffffffdf2fffff7c597fffff7c3fffffff18835) (.leaf 0)))
    let t6 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc53fffff14851fffff143ffffc4f13bff)
         (.leaf 0xffcfc76bfffffff8f476fffff8f3fffffffffe3b))
        (.node (.leaf 0xfffff5a8fefffffffd69fffff17d68ffd05fffff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffce9fffff3a06ffffff39c8ffffff39bff) (.leaf 0))
        (.node (.leaf 0xfffff76597ffc2affffffffff763fffffffffdd7) (.leaf 0)))
    let t7 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc56fffffffca7fffffffca6fffffffca5) (.leaf 0))
        (.node (.leaf 0xfffffffda3fffffffd80fffff68bfffffff1e422) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd2efffff4b7fffffffffc6efffff4b06f) (.leaf 0))
        (.node (.leaf 0xffd8dffc55ffd7840bfffffffffe09fffffffe08) (.leaf 0)))
    let t8 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc16057fffffff05013fffff04811ffffffffff)
         (.leaf 0xffe1dffffffffffffe1cfffffffe1bfffffffe1a))
        (.node (.leaf 0xfffff17d41fffff503fffffff15ffffffff1493f) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcc1fffffffcc0fffff2fffffffff2fbff) (.leaf 0))
        (.node (.leaf 0xfffff6d423fffff0a9b4fffff6cffffffffffdb2) (.leaf 0)))
    let t9 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff1d474fffff1cc24fffffffc72fffffffc71)
         (.leaf 0xfffff189c8ffcfc46ffffffff149acfffffffcaa))
        (.node (.leaf 0xfffff11d81fffff3b150ffcf641ffffffffffd80) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd06ffd0535904fffff40ffffffff40bff) (.leaf 0))
        (.node (.leaf 0xfffffffdecfffff7affffffff7abfffffffffd93) (.leaf 0)))
    let t10 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff127fffffff123fffffff11ffffffff11845)
         (.leaf 0xfffffffe35fffff14a34fffffffe33fffff8cbff))
        (.node (.leaf 0xfffff58ffffffff58bfffffffffd61fffff583ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff383fffffffffcdffffffffcdeffcdb213ff) (.leaf 0))
        (.node (.leaf 0xfffff753fffffffffdd3fffff74bfffffff747ff) (.leaf 0)))
    let t11 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff283ffffc9fffffffffffffc9efffffffc9d) (.leaf 0))
        (.node (.leaf 0xfffff1488ffffffffd9e0219d023ffffd9c66bff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd28fffff49ffffffff49bfffffffffd25) (.leaf 0))
        (.node (.leaf 0xfffff0ed97fffff18834fffff81203fffff0aa02) (.leaf 0)))
    let t12 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff0c430fffff0bfffffc2e0b42cfffff0afff)
         (.leaf 0xffe27fffffffe1d41ffffffffffe26ffcf204225))
        (.node (.leaf 0xfffff1cfffffd5504154fffff54d52fffffffced) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff347fffffff340cffffff33bfffffff337ff) (.leaf 0))
        (.node (.leaf 0xfffffffdc1fffffffd57fffff1e48ffffffffdc0) (.leaf 0)))
    let t13 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff2388dfffff23007fffff22c8afffff22488) (.leaf 0))
        (.node (.leaf 0xffd9141ffffffffffd90fffff63ffffffffffd8e) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff457ff0211444fffffcb4077fffffffffd12) (.leaf 0))
        (.node (.leaf 0xfffff1e5f5fffff3cffffffffffdf7fffffffdf6) (.leaf 0)))
    let t14 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc60fffff17c5efffff1745cfffff16c5a)
         (.leaf 0xfffff5c638fffff90bfffffff907fffffff46fff))
        (.node (.leaf 0xfffff5c48ffffffffd70ffd6fffd4afffff5bbff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff3d3fffffff3cffffffff3c8c8fffffffcf1) (.leaf 0))
        (.node (.leaf 0xffde028ffffffff77fffffc93ffffffffffffdde) (.leaf 0)))
    let t15 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff2b8adfffffffcacfffff2afff023ff023ff) (.leaf 0))
        (.node (.leaf 0xfffffffce3fffff0a9a8fffffffda7fffffffd73) (.leaf 0)))
       (.node
        (.node (.leaf 0xffcb43cfffffd16ffffffffff4cffffffffffd32) (.leaf 0))
        (.node (.leaf 0xfffffffe10fffffffe0ffffff83bfffffffffe0d) (.leaf 0)))
    let t16 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff043fffffff03c0effc0dffc0cfffffffc0b)
         (.leaf 0xfffff097fffffffffe19ffe18ffffffffffffe17))
        (.node (.leaf 0xfffffffd3effd3d0f7fffffff4f3fffffffffd3b) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcbdfffff2f3ffffcbbfffffffcb4fffff) (.leaf 0))
        (.node (.leaf 0xfffff6c7fffffff6c023fffff0a822fffffffdaf) (.leaf 0)))
    let t17 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff18bfffffff1c06ffffff1486efffff1b46c)
         (.leaf 0xfffff933fffffff92ffffffff77da3fffffffe4a))
        (.node (.leaf 0xfffffffd7ffffff5f97dfffff4b57cfffff5ed7a) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff14901ffd00ffffffffff3fcfefffff20cfd) (.leaf 0))
        (.node (.leaf 0xffd1a28ffffffff7a552fffff074edfffff545e8) (.leaf 0)))
    let t18 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff11043fffff10841fffffffc40ffc3ffffff)
         (.leaf 0xffe317f230ffe2fffffffffffffe2effe2d023ff))
        (.node (.leaf 0xfffff57ffffffffffd5efffffffd5dfffff570fe) (.leaf 0)))
       (.node
        (.node (.leaf 0x20dd0f7ffffc79ffffffffff1e4dcffc52fffff) (.leaf 0))
        (.node (.leaf 0xfffff743ffffdcfffffffffff3b1cefffff737ff) (.leaf 0)))
    let t19 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff273fffffff26fffffc9affffffffff267ff) (.leaf 0))
        (.node (.leaf 0xfffffffd9bfffff66bfffffffffd99fffff1e55d) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff493fffffffffd23fffff48bfffffffffd21) (.leaf 0))
        (.node (.leaf 0xfffff80476fffff65c34ffe00ffd17ffcca28fff) (.leaf 0)))
    let t20 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc2a0a7ffffc2809c26fffff09424fffffffc23)
         (.leaf 0xfffff1e624ffe23ffffffffff88bfffffff1e621))
        (.node (.leaf 0xfffff54550ffd4fffd4efffff537ffffd4c52d4a) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcccfffffffccbffccaffffffffff1cfff) (.leaf 0))
        (.node (.leaf 0xfffffffc08fffff6fffffffffffdbefffffffdbd) (.leaf 0)))
    let t21 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc87fffffffc86fffff217fffffff213ff) (.leaf 0))
        (.node (.leaf 0xffd8dffffffffff1218cfffff62ffffffffffd8a) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff447fffffff443fffffff43fff0210e023ff) (.leaf 0))
        (.node (.leaf 0xfffffffdf5fffff7d197fffff65ffffffffffdf3) (.leaf 0)))
    let t22 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff16458fffff15c56fffffffc55fffffffc54)
         (.leaf 0xfffffffe40fffffffe3fffe1d66bffffe3e023ff))
        (.node (.leaf 0xfffffffd6dffcdbffffffffff5b16bfffff11ced) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff3c0effffff3b8edfffff3b0ebfffff3abff) (.leaf 0))
        (.node (.leaf 0xffdddffffffffff773fffffffffddbfffff76bff) (.leaf 0)))
    let t23 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffcaafffffffc07fffffffca9fffffffca8) (.leaf 0))
        (.node (.leaf 0xfffffffda6ffd6fffda5ffda4ffffffffff54d99) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd31fffff18fffffd30ffffffffff4bfff) (.leaf 0))
        (.node (.leaf 0xfffffffe0cfffffffe0bffd78023fffffffffe0a) (.leaf 0)))
    let t24 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff0701bfffff06819fffff063fffffffffc17)
         (.leaf 0xffd71ffffffffff87876fffff36d3fffcca40bff))
        (.node (.leaf 0xfffff51fffffd4651544fffff50ffffffffffd42) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff023fffffffffcc4fffffffcc3fffff30bff) (.leaf 0))
        (.node (.leaf 0xfffff6e06ffffffffdb7ffdb6ffffffffff36c8f) (.leaf 0)))
    let t25 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc7d1f07bfffff1ebfffffff1e478fffff1dc76)
         (.leaf 0xffe2f41ffffffffffe4ffffffffe4efffff937ff))
        (.node (.leaf 0xfffff61bfffffffffd85fffffffd84fffff60d82) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff427fffffffffd08fffffffc13fffff41fff) (.leaf 0))
        (.node (.leaf 0xffd74463fffffffffdeffffff7bbfffffff7b7ff) (.leaf 0)))
    let t26 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc4dfffff133fffffff12ffffffff12bff)
         (.leaf 0xfffff8ea39fffffffe38ffd4fffe37fffff8dbff))
        (.node (.leaf 0xfffff59ffffffffffd66fffff597fffffffffd64) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff397fffffff390e3fffff340e2fffffffce1) (.leaf 0))
        (.node (.leaf 0xfffff67ffffffff75bfffffff757ffffd91023ff) (.leaf 0)))
    let t27 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffca4fffff28ffffffffffca2fffffffca1) (.leaf 0))
        (.node (.leaf 0xfffff2ada1fffffffda0ffd1a67ffffffff22c6f) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff4ac8ffffff18834fffff4abfffffffffd29) (.leaf 0))
        (.node (.leaf 0xfffff81ffffffffffd94fffff81bfffffffffe05) (.leaf 0)))
    let t28 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc390e037fffff0d835fffffffc34fffff0cc32)
         (.leaf 0xfffffffe2afffffffe29fffff8a0cfffcca67fff))
        (.node (.leaf 0xfffff563ffffcb4ffd57fffffffcc8ffd5652fff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff35cd6fffff354d4ffcd3ffffffffff34823) (.leaf 0))
        (.node (.leaf 0xfffffffdc8fffffffdc7ffdc6715c4fffff70dc2) (.leaf 0)))
    let t29 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff253ffffc93ffffffffff24891fffff2408f) (.leaf 0))
        (.node (.leaf 0xfffffffd94ffd30ffd93ffd1640bfffffffffd92) (.leaf 0)))
       (.node
        (.node (.leaf 0xffd1c46fffffd1afffffffd1946117ffd16023ff) (.leaf 0))
        (.node (.leaf 0xfffffffdfafffffffcdefffff7e4cffffff7e3ff) (.leaf 0)))
    let t30 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc64fffffffc63ffffffffff18bfffffff187ff)
         (.leaf 0xfffffffe46ffc79ffe45fffffffe44fffff90fff))
        (.node (.leaf 0x2176023ffffd75fffffffd7446173fffff5cbff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff3e068fffff3dfffffcf6ffffffffffffcf5) (.leaf 0))
        (.node (.leaf 0xfffff72c71fffffffde3021e2023ffffde1fffff) (.leaf 0)))
    let t31 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffcb41cc35fffffffcb3fffff2c8b1fffff2c0af) (.leaf 0))
        (.node (.leaf 0xfffffffdabfffff6a823fffff6a48ffffff35bff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd37fffffffd36ffcb941fffffd354d3ff) (.leaf 0))
        (.node (.leaf 0xfffff545cefffff84ffffffff84bfffffff847ff) (.leaf 0)))
    .node
     (.node
      (.node (.node (.node t0 t1) (.node t2 t3)) (.node (.node t4 t5) (.node t6 t7)))
      (.node (.node (.node t8 t9) (.node t10 t11)) (.node (.node t12 t13) (.node t14 t15))))
     (.node
      (.node (.node (.node t16 t17) (.node t18 t19)) (.node (.node t20 t21) (.node t22 t23)))
      (.node (.node (.node t24 t25) (.node t26 t27)) (.node (.node t28 t29) (.node t30 t31))))
  acceptDepth := 2
  acceptTree :=
    .node
     (.node
      (.leaf 0x1901b044220400515046c35aea4001b1900020107708c64f270140c0cae68bec)
      (.leaf 0x59827002288143648186))
     (.node (.leaf 0x204026659413b06050420112a403c8c669401083802e8961325a0043dd5c4aa4) (.leaf 0))

/-- Exact 570-state minimal DFA `D_7` over `Sym` accepting `E_7` (Figure 8, `n = 7`). -/
@[expose] def cosmoDFA_7 : CompactDFA where
  alphabetSize := 4
  numStates := 570
  start := 0
  deadCode := 1023
  transDepth := 8
  transShift := 2
  transSlotMask := 3
  stateBits := 10
  stateMask := 1023
  transTree :=
    let t0 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff02408fffff01fffffc0601404ffc0300801)
         (.leaf 0xfffffffe0ffffff8393dfffff837fffffffffe0c))
        (.node (.leaf 0xffd35ffffffffffffd34fffffffd33fffff4c867) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff2cbfffffff2c7fffffffffcb0fffffffcaf) (.leaf 0))
        (.node (.leaf 0xfffff69bfffffffffd5ffffff303fffffff697ff) (.leaf 0)))
    let t1 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc65fffff193fffffff18c62fffff0b461) (.leaf 0))
        (.node (.leaf 0xffcf240bfffffffffd6efffff2f402fffff5b7ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xffcf8ffffffffff3dfffffcf63d4f4fffff193ff) (.leaf 0))
        (.node (.leaf 0xfffffffddbfffffffdccfffff5c3ffffd55ffc4c) (.leaf 0)))
    let t2 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff0f43cfffffffc3bffc3affffffffffffc39)
         (.leaf 0xfffffffe2afffff8a7fffffffffd41ffe28fffff))
        (.node (.leaf 0xfffff25156fffff34127ffd55fffffffcd53cfff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff35bffffcd5ffffffffff353fffffff34fff) (.leaf 0))
        (.node (.leaf 0xffc6affdc1fffffffdc0fffffffdbffffff6f93d) (.leaf 0)))
    let t3 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc8dfffffffc8cfffff22ffffffffffc8a) (.leaf 0))
        (.node (.leaf 0xfffffffd8affc6affd89fffffffd88fffffffd87) (.leaf 0)))
       (.node
        (.node (.leaf 0xffd1501ffffffff453fffffffffd13fffff44bff) (.leaf 0))
        (.node (.leaf 0xfffff7dbfffffff7d4b4fffff74981fffff7d3ff) (.leaf 0)))
    let t4 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff08821fffffffc20fffffffc1fffc1e077ff)
         (.leaf 0xfffff873fffffff86fffffe1affffffffff0b619))
        (.node (.leaf 0xfffff52002fffffffd47ffd46ffd45fffff513ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcc4fffffffcc3ffc2dfffffffcc2fffff) (.leaf 0))
        (.node (.leaf 0xffdb31bffffffff56528fffff6c9b1fffffffdb0) (.leaf 0)))
    let t5 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff1f47cfffff1ec02fffff1e879fffff1e3ff) (.leaf 0))
        (.node (.leaf 0xfffffffd7dfffff5f020fffff5ec02fffffffd7a) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff063fffffff41802fffff2cffffffffffd05) (.leaf 0))
        (.node (.leaf 0xfffffffdeafffff7a7ffffdda01ffffffffffde8) (.leaf 0)))
    let t6 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff14450fffff13c4efffff137fffffffffc4c)
         (.leaf 0xfffffffe37fffff80586fffff163fffffffffe36))
        (.node (.leaf 0xffcf21bffffffffffd63ffd623cffffffff107ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff39bfffffffffce5fffffffc11fffff393ff) (.leaf 0))
        (.node (.leaf 0xffcd3ffffffffffffdd0fffffffd78fffffffdcf) (.leaf 0)))
    let t7 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffca2ffca1fffffffca0fffffffc9f2789d) (.leaf 0))
        (.node (.leaf 0xfffffffd9afffff6653dfffff66002fffffffd97) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd21ffd26ffd25fffff493ffffd2309922) (.leaf 0))
        (.node (.leaf 0xfffff80bfffffff804b3ffcae40bfffffffffe00) (.leaf 0)))
    let t8 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc15ffc1404ffffffff04811fffff0400f)
         (.leaf 0xfffff853fffffff84ffffffff84bffffe11fffff))
        (.node (.leaf 0xfffff4f93dfffffffd3cffd3bffffffffffffd3a) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffc30fffff0b4bcfffff2effffffff2e8b9) (.leaf 0))
        (.node (.leaf 0xffdacfffffffdab22ffffffff343ffffd15fffff) (.leaf 0)))
    let t9 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc7101c701bffffffff1bbffffc6d1b06b) (.leaf 0))
        (.node (.leaf 0xffd75ffc9dffd74ffffffffffffd73fffff5cbff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff403fffffffffcfffffff3fbfffffffffcfd) (.leaf 0))
        (.node (.leaf 0xfffff78ffffffff78bfffffffffde1fffff783ff) (.leaf 0)))
    let t10 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc47fffff11bfffffff117fffffff113ff)
         (.leaf 0xffe18fffffffe31ffffffffffffe30ffe2f2e62e))
        (.node (.leaf 0xfffffffd5efffff577fffffffffd5cfffff56c02) (.leaf 0)))
       (.node
        (.node (.leaf 0xffcdeffffffffff37467fffff098dcffcdb0e3ff) (.leaf 0))
        (.node (.leaf 0xffdca2e5c9fffff721c7fffff4f7ffffdc6ffd89) (.leaf 0)))
    let t11 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff25895fffff253fffffffffc93fffffffc92) (.leaf 0))
        (.node (.leaf 0xfffffffd93ffd923d591fffff643fffffffffd8f) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff47bffffd1d01d1cfffff46ffffffffffd1a) (.leaf 0))
        (.node (.leaf 0x1dfb01ffffffffffdfafffffffd3dffd79fffff) (.leaf 0)))
    let t12 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff0c430fffff0bc2efffff0b42cfffff0afff)
         (.leaf 0xfffffffe23fffff88bffffd6201fffffe2127bff))
        (.node (.leaf 0xfffffffd4e01fff01ffffffff537fffffffffd4c) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffccdfffff33062fffff32c02fffff32bff) (.leaf 0))
        (.node (.leaf 0xfffff6ebffffdb9ffffffffffffdb8fffff6dfff) (.leaf 0)))
    let t13 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff217ffffc84ffffffffff20ffffffff20bff) (.leaf 0))
        (.node (.leaf 0xfffff613fffffff60ffffffff608b4fffffffd81) (.leaf 0)))
       (.node
        (.node (.leaf 0xffd0e437ffffd0cffffffffff42ffffffffffd0a) (.leaf 0))
        (.node (.leaf 0xfffffffdf1fffffffdf0fffffffdeffffff7b862) (.leaf 0)))
    let t14 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc5affc59fffffffc58ffffffffff15fff) (.leaf 0xffdc6ffffffffffffd54))
        (.node (.leaf 0xfffff5a7ffffc7effffffffffffd68fffff59d3d) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffceefffff3b7fffffff3b3fffffff3afff) (.leaf 0))
        (.node (.leaf 0xfffffffdd6fffffffdd5fffffffd89fffffffdd4) (.leaf 0)))
    let t15 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff2abfffffffffca9fffffffca8fffff29fff) (.leaf 0))
        (.node (.leaf 0xfffff683fffffffffd9ffffff50bfffffff67bff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff4bbfffffffffd2dffd2c4afffffd2affd25) (.leaf 0))
        (.node (.leaf 0xffd75ffe05ffdcdffffffffff81ffffffff81bff) (.leaf 0)))
    let t16 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffffffffff0380dffc0cffc0bfffffffc0a)
         (.leaf 0xfffff0d93dfffffffe10fffffffccffffff2f57e))
        (.node (.leaf 0xfffff4e7fffffff4e3fffffffffd37fffff4dbff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff2e0b7ffcb6ffffffffff2d4b4fffffffcb3) (.leaf 0))
        (.node (.leaf 0xffdaaffffffffff6a7ffffda801ffffffff69d3d) (.leaf 0)))
    let t17 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff1a802fffff1a7fffffff1a067fffffffc66) (.leaf 0))
        (.node (.leaf 0xfffff1a81ffffff25171fffff5c127fffffffd6f) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff3f3fffffff3effffffffffcfaffcf9fffff) (.leaf 0))
        (.node (.leaf 0xfffff77ffffffffffddefffffffdddfffffffddc) (.leaf 0)))
    let t18 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff10ffffffff10bfffffff10440fffff0fc3e)
         (.leaf 0xffe2dffffffffffffe2cfffff2f619fffffffe2b))
        (.node (.leaf 0xfffffffd5afffff567fffffffffd58fffffffd57) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff0bffffffffffcdaffcd9ffffffffff360d7) (.leaf 0))
        (.node (.leaf 0xfffffffdc5fffffffdc4fffff70d3dfffff70bff) (.leaf 0)))
    let t19 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc91ffc90ffffffffffffc8ffffffffc8e) (.leaf 0))
        (.node (.leaf 0xfffffffd8efffffffd8dfffff633fffffff62fff) (.leaf 0)))
       (.node
        (.node (.leaf 0xffd19ffffffffff463fffffff1a917fffffffd16) (.leaf 0))
        (.node (.leaf 0xfffff15c30fffff7e402fffff7e3ff01df701fff) (.leaf 0)))
    let t20 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc2a0a428fffff09ffffffff09bffffc2509023)
         (.leaf 0xfffffffe20fffffffe1ffffff87bfffffff877ff))
        (.node (.leaf 0x1d4b01fffffd4afffffffc2b3d7fffffff527ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff327fffffff02cc8fffff31cc6fffff317ff) (.leaf 0))
        (.node (.leaf 0xfffffffdb6fffff6d7ffffc6affffffffffffdb4) (.leaf 0)))
    let t21 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc81fffff203fffffffffc7fffc7efffff) (.leaf 0))
        (.node (.leaf 0xfffffffc61fffff60002ffd7fffffffffff0b57e) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd09fffffffd08fffff37bfffffff41fff) (.leaf 0))
        (.node (.leaf 0xfffffffdedfffffffdecfffffffdebffdb3fffff) (.leaf 0)))
    let t22 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff15bfffffffffc55fffffffc54fffff14c52)
         (.leaf 0xfffff0b402ffe3901ffffffff8e3fffffff74802))
        (.node (.leaf 0xffd48ffffffffff59bfffffff597fffffffffd64) (.leaf 0)))
       (.node
        (.node (.leaf 0xffcea01ffffffff3a7fffffffffce8fffffffce7) (.leaf 0))
        (.node (.leaf 0xfffff74d3dffdd2ffffffffff6effffffffffdd1) (.leaf 0)))
    let t23 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffca6fffffffca5fffff293fffffff28fff) (.leaf 0))
        (.node (.leaf 0xfffff677ffffd9cffffffffffffd71fffff66fff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff4a7fffffffffd28fffffffcd1fffffffd27) (.leaf 0))
        (.node (.leaf 0xffdceffe05fffffffdb4fffffffe04fffffffe03) (.leaf 0)))
    let t24 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc1c06ffffffff06819fffff06017fffff05bff)
         (.leaf 0xffe180e3fffffffffe17fffff85bfffffff857ff))
        (.node (.leaf 0xfffffffd43fffff50941fffff108d1ffd40ffd3f) (.leaf 0)))
       (.node
        (.node (.leaf 0x1cc1303fffffffffcbffffffffcbeffcbdfffff) (.leaf 0))
        (.node (.leaf 0x1daf01ffffffffffdaefffffffc5afffff6b7ff) (.leaf 0)))
    let t25 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff1dc76fffff1d474fffffffc73fffff1cbff) (.leaf 0))
        (.node (.leaf 0xfffff5e578fffffffd77fffff497fffffffffd76) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd04fffff40ffffffff40bfffffffffd01) (.leaf 0))
        (.node (.leaf 0xfffff79ffffffffffde6ffde52e4e1fffffffde4) (.leaf 0)))
    let t26 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc4bfffffffc4afffff127ffffc480e3ff)
         (.leaf 0xfffff8d7fffffffffe34ffe3309bffffe32fffff))
        (.node (.leaf 0xfffffffd61fffffffd60fffff1bffffffff5095f) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffce3ffce2ffce1fffff383fffffff2f4df) (.leaf 0))
        (.node (.leaf 0xffdceffcf4ffdcd22ffffffffffdccfffff72fff) (.leaf 0)))
    let t27 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc9cfffffffc9bfffff26899fffff26097) (.leaf 0))
        (.node (.leaf 0xfffffffd96fffffffd95fffff6507cfffff5e7ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff15d21fffffffd20fffff47ffffffff02fff) (.leaf 0))
        (.node (.leaf 0xffdffffffffffffffdfeffdfd3cffffffff7f3ff) (.leaf 0)))
    let t28 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff0e3fffffff0dffffffff0d835ffc340cc32)
         (.leaf 0xfffffffe27fffffffe26fffffffe25fffffffe24))
        (.node (.leaf 0xfffffffd54fffffffd53fffff54951fffff5414f) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff060d2fffff108d1fffff340cffffffffcce) (.leaf 0))
        (.node (.leaf 0xffdbdffffffffff6f3fffffff6ed34fffff467ff) (.leaf 0)))
    let t29 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff227ffffc88ffffffffffffc87fffffffc86) (.leaf 0))
        (.node (.leaf 0xfffffffc02fffff61bfffffff0acb4fffff1a985) (.leaf 0)))
       (.node
        (.node (.leaf 0x1d111bffffffff443fffffffffd0fffca03cfff) (.leaf 0))
        (.node (.leaf 0xfffff137fffffff7cc02ffdcd1bfffffdf2fffff) (.leaf 0)))
    let t30 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff18020fffff17c5efffff1745cfffff16fff) (.leaf 0))
        (.node (.leaf 0xfffffffd6cfffffffd6bfffffffc0701d6a01fff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff3cfffffcf2ffffffffff3c7ff01cf03bfff) (.leaf 0))
        (.node (.leaf 0xffdda1bffffffffffdd9fffff763fffffffffdd7) (.leaf 0)))
    let t31 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffcaeffffffffff2b7fffffffffcacfffffffcab) (.leaf 0))
        (.node (.leaf 0xfffff693ffffda301ffffffff68bfffffffffda1) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff2f531fffff35bffffd30ffffffffff4bfff) (.leaf 0))
        (.node (.leaf 0xffe0b2e4e1fffffffcc3fffff82a09fffffffe08) (.leaf 0)))
    .node
     (.node
      (.node (.node (.node t0 t1) (.node t2 t3)) (.node (.node t4 t5) (.node t6 t7)))
      (.node (.node (.node t8 t9) (.node t10 t11)) (.node (.node t12 t13) (.node t14 t15))))
     (.node
      (.node (.node (.node t16 t17) (.node t18 t19)) (.node (.node t20 t21) (.node t22 t23)))
      (.node (.node (.node t24 t25) (.node t26 t27)) (.node (.node t28 t29) (.node t30 t31))))
  acceptDepth := 2
  acceptTree :=
    .node
     (.node
      (.leaf 0x2889c414090504070000022802c619c9000d90010219c118693814181ab9c5e8)
      (.leaf 0x220a04c11740800))
     (.node (.leaf 0x19d000a4c48004100264a11ce8200808801324050007180102c08900a032330c) (.leaf 0))

/-- Exact 513-state minimal DFA `D_8` over `Sym` accepting `E_8` (Figure 8, `n = 8`). -/
@[expose] def cosmoDFA_8 : CompactDFA where
  alphabetSize := 4
  numStates := 513
  start := 0
  deadCode := 1023
  transDepth := 8
  transShift := 2
  transSlotMask := 3
  stateBits := 10
  stateMask := 1023
  transTree :=
    let t0 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff02408fffff01fffffc0601404ffc0300801) (.leaf 0xfffff723ff))
        (.node (.leaf 0xffccc18bfffffffffd29ffd2801ffffffffffd27) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff2b3fffffffffcabfffff2a8a9fffff2a3ff) (.leaf 0))
        (.node (.leaf 0xfffffffd9affd99ffffffffffffd98fffff65fff) (.leaf 0)))
    let t1 : NatTree :=
      .node
       (.node
        (.node (.leaf 0x1c6318bffffc611805ffffff17802fffff177ff) (.leaf 0))
        (.node (.leaf 0xfffff593ffffd63ffffffffffffd62fffff587ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcedffcecffffffffffffcebfffff3abff) (.leaf 0))
        (.node (.leaf 0xfffffffdcdfffffffdccfffffffdcbfffffffdca) (.leaf 0)))
    let t2 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff0f03bfffff0e839fffff0e037fffffffc07) (.leaf 0))
        (.node (.leaf 0xfffffffd48fffff51ffffffff51bfffffff517ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff337ffffcccffffffffffffccb01cca28fff) (.leaf 0))
        (.node (.leaf 0xfffff6d7fffffff13c87fffff4b53cfffff6d3ff) (.leaf 0)))
    let t3 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc89ffc88fffffffc87fffff21885fffff21083) (.leaf 0))
        (.node (.leaf 0xfffffffd80fffffffd7ffffff5f820ffcaefffff) (.leaf 0)))
       (.node
        (.node (.leaf 0xffd0bffffffffffffd0afffff427fffffffffd08) (.leaf 0))
        (.node (.leaf 0xfffff179eafffff7a420fffffffde8fffff79fff) (.leaf 0)))
    let t4 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc2308821fffff0801ffffffffc1efffffffc1d) (.leaf 0))
        (.node (.leaf 0xfffff1781dfffff20136fffffffcaffffff4d7ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xffc9dfffffffcbe0d3fffffff0affffffffffcbd) (.leaf 0))
        (.node (.leaf 0xfffffffda8fffffffda7ffda6ffffffffffffda5) (.leaf 0)))
    let t5 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc76fffff1d7fffffff1d3fffffff1cfff) (.leaf 0))
        (.node (.leaf 0xfffffffd73fffff5cbff01d7101ffffffff5c3ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcfcffc9c39fffffcfbffffffffff3ebff) (.leaf 0))
        (.node (.leaf 0xfffffffddcfffffffc20fffff76ffffffff76802) (.leaf 0)))
    let t6 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff13bfffffffffc4dfffffffc4cfffff12fff) (.leaf 0))
        (.node (.leaf 0xfffff4fbfffffffffd57ffd5655554fffff54fff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcdefffffffcddfffff373fffffffffcdb) (.leaf 0))
        (.node (.leaf 0xfffff703fffffff45002ffd8affffffffffffd5d) (.leaf 0)))
    let t7 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff267fffffffffc98fffffffc97ffc96fffff) (.leaf 0))
        (.node (.leaf 0xfffffffd8cfffff62fffffd8affccefffffffd89) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd1dfffff4711bfffff46919fffffffd18) (.leaf 0))
        (.node (.leaf 0xffd76fffffffdf501ffffffffffd35fffffffdf4) (.leaf 0)))
    let t8 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff053ffffc1304bfffffff04410fffff03c0e) (.leaf 0))
        (.node (.leaf 0xfffff4c3ffffd2fffffffffffffd2efffff4b402) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff2dffffffff2dbfffffff2d4b4fffff2ccb2) (.leaf 0))
        (.node (.leaf 0xfffffffda1fffffffd1efffffffda0ffd9fffd9e) (.leaf 0)))
    let t9 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff1b86dfffff0ac6cfffff1affffffff1a869) (.leaf 0))
        (.node (.leaf 0xffc6ffffffffd6bfffffffd6afffffffd6901fff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff3dbffffcf5ffcf4fffff3cfffffcf201cf1) (.leaf 0))
        (.node (.leaf 0xfffff757fffffffffdd4fffff74ffffffff74bff) (.leaf 0)))
    let t10 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc44fffffffc43ffc420d3fffffffffc41) (.leaf 0))
        (.node (.leaf 0xfffffffd4efffff537fffffffffca6ffc5effd4c) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcd6fffff357fffffff353fffffffffcd3) (.leaf 0))
        (.node (.leaf 0xfffffffdbcffdbbfffffffdbaffffffffff6e7ff) (.leaf 0)))
    let t11 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff247fffffffffc90fffffffc8ffffff23bff) (.leaf 0))
        (.node (.leaf 0xfffff557fffffff61535fffffffd39fffffffd84) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff453fffffffffd13ffd12ffccefffff44441) (.leaf 0))
        (.node (.leaf 0xfffff7c3ffffddd01ffffffffffdefffdeefffff) (.leaf 0)))
    let t12 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff0c831ffc300bc2efffff0b42cfffff0ac2a) (.leaf 0))
        (.node (.leaf 0xfffff50002fffffffd3ffffff4f93dfffffffd3c) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcc5fffffffcc4fffffffc10fffff30fff) (.leaf 0))
        (.node (.leaf 0xffdaf18bffffdaeffffffffff6b7fffffffffdac) (.leaf 0)))
    let t13 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc7dffffffffffffc7cfffffffc7bfffff1ebff) (.leaf 0))
        (.node (.leaf 0xfffffffd79fffff5e3fffffff083fffffffffd77) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd03ffc5effffffffff40820fffff17901) (.leaf 0))
        (.node (.leaf 0xfffffffde3fffff78bfffffffffde1fffff783ff) (.leaf 0)))
    let t14 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc58fffff15ffffffff15855fffff15053) (.leaf 0))
        (.node (.leaf 0xfffffffd5dfffffffd36fffff2cffffffff573ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffce4fffffffce3fffffffce2fffff277ff) (.leaf 0))
        (.node (.leaf 0xffdc7ffdc6fffff0cdc5fffffffdc4ffd3afffff) (.leaf 0)))
    let t15 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffca2fffffffca1fffffffca0fffff27fff) (.leaf 0))
        (.node (.leaf 0xfffff28ffffffffffd92fffffffd91fffff64020) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff493fffffffffd23fffff48802fffffffd21) (.leaf 0))
        (.node (.leaf 0xfffffffdfcfffff7ec20fffff7ebfffffff7e402) (.leaf 0)))
    let t16 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffffffffff0340cffc0bffffffffffffc0a) (.leaf 0))
        (.node (.leaf 0xfffff4b020ffd14ffffffffff4affffffff4abff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcb1fffff2c0affffff2b802fffff2b7ff) (.leaf 0))
        (.node (.leaf 0xfffffffd8dfffffffd9dfffff673fffffffffd9b) (.leaf 0)))
    let t17 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff1a067fffffffc66fffff197fffffffffc64) (.leaf 0))
        (.node (.leaf 0xfffff5a020fffff59ffffffffffd66fffff597ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff3c3fffffffffc02ffcefffffffffff178ee) (.leaf 0))
        (.node (.leaf 0xfffff747fffffffffdd0fffff73fffffdcefffff) (.leaf 0)))
    let t18 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff103fffffff0fffffffff0fbfffffff0f7ff) (.leaf 0))
        (.node (.leaf 0xfffffffd4bfffffffd4afffffffd49fffff0a09b) (.leaf 0)))
       (.node
        (.node (.leaf 0xffcd2fffffffcd1ffffffffff343ffffccfffcce) (.leaf 0))
        (.node (.leaf 0x1db801fffffcb6ffffffffffffdb7fffffffdb6) (.leaf 0)))
    let t19 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff237fffffffffc8cffc8bfffffffc8afffff) (.leaf 0))
        (.node (.leaf 0xfffffffd83ffd82ffffffffff607fffffff0cbff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd10ffd0fffd0efffff43420fffffffd0c) (.leaf 0))
        (.node (.leaf 0xfffffffdedfffffffdecfffff7afffffcdafffff) (.leaf 0)))
    let t20 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc29fffff0a3ffffc2709825fffff093ff) (.leaf 0))
        (.node (.leaf 0xfffff4efffffd3affd39ffd38ffffffffff4dfff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcc2fffffffcc1fffff303fffffff178bf) (.leaf 0))
        (.node (.leaf 0xfffffffdabfffffffccefffffffdaafffffffda9) (.leaf 0)))
    let t21 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc79fffff0b7ffffc78ffffffffffffc77) (.leaf 0))
        (.node (.leaf 0xffd7618bfffffffffcb4fffffffd75fffff01d74) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff403ffffcffffffffffff3fbfffffff3f7ff) (.leaf 0))
        (.node (.leaf 0xfffff77ffffffff3bfffffddefffffffdddfffff) (.leaf 0)))
    let t22 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff14bffffc51fffffffc50ffffffffff13fff) (.leaf 0))
        (.node (.leaf 0xfffff56c20fffff56802fffff567fffffff5606d) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff387fffffff05bfffffff383fffffff37c02) (.leaf 0))
        (.node (.leaf 0xffdafffffffffffffdc3fffffffdc2fffffffdc1) (.leaf 0)))
    let t23 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff1789effc9dffffffffff2709bfffff26bff) (.leaf 0))
        (.node (.leaf 0xfffffffd8fffd8effffffffff637fffffffffd3d) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd20ffd1fffffffffff2011efffff2ccf8) (.leaf 0))
        (.node (.leaf 0xfffffffdf8ffc0701fffffdf7ffffffffffffdf6) (.leaf 0)))
    let t24 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc1c06fffffc1a067fffffff06017fffff05815) (.leaf 0))
        (.node (.leaf 0xfffff4d3fffffffffd33fffffffd32ffd3101fff) (.leaf 0)))
       (.node
        (.node (.leaf 0xffcbcffffffffff2ecbafffff2e7ffffcb8fffff) (.leaf 0))
        (.node (.leaf 0xffda401ffffffff2d7fffffff68ffffffff68bff) (.leaf 0)))
    let t25 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc72fffff1c7fffffffffc70ffc6ffffff) (.leaf 0))
        (.node (.leaf 0xfffffffd6ffffffffd6efffff5b7fffffff5b3ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcf9fffffffcf8fffffffcf7ffc52fffff) (.leaf 0))
        (.node (.leaf 0xfffff767ffffdd8ffffffffff75fffffdd6fffff) (.leaf 0)))
    let t26 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff12849fffff12047fffff11bfffffffffc45) (.leaf 0))
        (.node (.leaf 0xfffff54bfffffffffd51fffff543fffffffffd4f) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcdafffff367fffffffffcd8fffff35fff) (.leaf 0))
        (.node (.leaf 0xffdbfffcc1fffff6f935fffff6f7ffffd9601fff) (.leaf 0)))
    let t27 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff257fffffffffc94fffffffc93fffffffc92) (.leaf 0))
        (.node (.leaf 0xffd8818bffffd87ffffffffffffd86fffffffcde) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff45fff01d1601fffffd15fffffffc28fffff) (.leaf 0))
        (.node (.leaf 0xfffffffdf3fffff143fffffffffdf2ffdf1fffff) (.leaf 0)))
    let t28 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc36ffffffffffffc35fffff0d3fffffff0cfff) (.leaf 0))
        (.node (.leaf 0xfffff513fffffff50c02fffffffd42fffff5041e) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff327ffffcc801ffffffff31ffffffffffcc6) (.leaf 0))
        (.node (.leaf 0xfffff6cffffffffffdb201db101ffffffff6c3ff) (.leaf 0)))
    let t29 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff20881fffff203fffffffffc7ffffffffc7e) (.leaf 0))
        (.node (.leaf 0xfffff5f7fffffff5f3fffffffffd7bfffff5ebff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff41ffffffffffd06fffff417ffffd04fffff) (.leaf 0))
        (.node (.leaf 0xfffffffde6fffff797ffffc5effd39fffffffde4) (.leaf 0)))
    let t30 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff17020fffffffc5bfffffffc5afffff167ff) (.leaf 0))
        (.node (.leaf 0xfffffffd60fffff447fffffff57ffffffff57bff) (.leaf 0)))
       (.node
        (.node (.leaf 0x1ce918bffffce839fffffce6ffffffffff397ff) (.leaf 0))
        (.node (.leaf 0xfffff727fffffff00bfffffffffd86ffdc8fffff) (.leaf 0)))
    let t31 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffca7fffffffca6ffca5fffff01ca428fff) (.leaf 0))
        (.node (.leaf 0xffd9618bfffffffffd95fffffffd94fffffffd93) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff0f3fffffffffd26fffffffd25fffff18bff) (.leaf 0))
        (.node (.leaf 0xfffffffe00ffdbfffdffffdfeffffffffffffdfd) (.leaf 0)))
    .node
     (.node
      (.node (.node (.node t0 t1) (.node t2 t3)) (.node (.node t4 t5) (.node t6 t7)))
      (.node (.node (.node t8 t9) (.node t10 t11)) (.node (.node t12 t13) (.node t14 t15))))
     (.node
      (.node (.node (.node t16 t17) (.node t18 t19)) (.node (.node t20 t21) (.node t22 t23)))
      (.node (.node (.node t24 t25) (.node t26 t27)) (.node (.node t28 t29) (.node t30 t31))))
  acceptDepth := 2
  acceptTree :=
    .node
     (.node (.leaf 0x404c02cc14510508080020380000a00c45d2006d008219846313828606ace5e8) (.leaf 0))
     (.node (.leaf 0x21004320a20284831b201482d0000a00023a01d0000060011201a014408220) (.leaf 0))

/-- Exact 430-state minimal DFA `D_9` over `Sym` accepting `E_9` (Figure 8, `n = 9`). -/
@[expose] def cosmoDFA_9 : CompactDFA where
  alphabetSize := 4
  numStates := 430
  start := 0
  deadCode := 1023
  transDepth := 7
  transShift := 2
  transSlotMask := 3
  stateBits := 10
  stateMask := 1023
  transTree :=
    let t0 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff02408fffff01fffffc0601404ffc0300801)
         (.leaf 0xfffffffd1dfffff473fffffffffd1bfffff46bff))
        (.node
         (.leaf 0xfffff2a0a7fffff29bfffffff297fffffff293ff)
         (.leaf 0xfffffffd8dffd8cffffffffffffc45fffff62fff)))
       (.node
        (.node
         (.leaf 0xfffffffc60ffc5f01fffffc5e1745cfffff16fff)
         (.leaf 0xffd58ffffffffffffd57fffffffd56ffd5501fff))
        (.node (.leaf 0xfffffffce2fffff38445fffff168e0fffff37fff) (.leaf 0)))
    let t1 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff0effffffff0e839fffff0e037fffff0d835)
         (.leaf 0xfffffffd3bffd3affffffffffffca2fffffffd39))
        (.node
         (.leaf 0xfffff317fffffff31002fffffffcc3fffffffc02)
         (.leaf 0xfffffffda5fffffffc52fffffffda4fffff68fff)))
       (.node
        (.node
         (.leaf 0xfffff20ffffffff20bffffc81fffffffc80fffff)
         (.leaf 0xfffff5dffffffff5dbfffffffffd75ffd74fffff))
        (.node (.leaf 0xfffff40445ffd00ffffffffffffcffffcfe01fff) (.leaf 0)))
    let t2 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc2208420fffffffc1ffffffffc1efffffffc1d)
         (.leaf 0xfffffffd2efffff4b445fffff4b3fffffffffd2b))
        (.node
         (.leaf 0xfffff2dbffffcb5ffffffffffffcb401cb324fff)
         (.leaf 0xfffff65fff01c0701ffffffff4b3fffffff09fff)))
       (.node
        (.node
         (.leaf 0xfffffffc70fffff0b3ffffc6fffffffffffffc6e)
         (.leaf 0xfffff5a045fffffffd67fffffffd66ffd65fffff))
        (.node (.leaf 0xfffffffcf2fffff3c4f0fffff3bcee01ced01fff) (.leaf 0)))
    let t3 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc4dffffffffff133fffffff00bfffffffffc4b)
         (.leaf 0xffd4affffffffffffd49fffff483fffffff52052))
        (.node (.leaf 0xffcd4ffcb7fffff34fffffcd201cd1fffff168d0) (.leaf 0)))
       (.node
        (.node
         (.leaf 0x1c9424ffffffffffc92fffffffc91fffffffc90)
         (.leaf 0xfffffffd82fffff607fffffffffcaffffff603ff))
        (.node (.leaf 0xfffff43802fffffffd0dfffff4301efffff42c02) (.leaf 0)))
    let t4 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff053ffffc1304bfffffff04410fffff03c0e)
         (.leaf 0xfffff49ffffffffffd26fffff497fffffff493ff))
        (.node
         (.leaf 0xfffffffcaffffff2bbfffffff2b7fffffff168ac)
         (.leaf 0xfffffffd89fffff5cbfffffffffd92fffff647ff)))
       (.node
        (.node
         (.leaf 0xffc69ffffffffff1a3fffffffffc67fffff19bff)
         (.leaf 0xfffffffd60fffff57ffffffffffd5efffff577ff))
        (.node (.leaf 0xffce9ffffffffff3a045fffffffce7ffc4dfffff) (.leaf 0)))
    let t5 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc44fffffffc43fffffffc42ffc41103ff)
         (.leaf 0xffd43ffffffffff50bfffffff507fffffffffd40))
        (.node
         (.leaf 0xffc8d333ffffccbffffffffff32bfffffffffcc9)
         (.leaf 0xfffff6b3ffffdabfffffffdaaffffffffffffda9)))
       (.node
        (.node
         (.leaf 0xfffff22ffffffffffc8afffff227fffffffffc88)
         (.leaf 0xffd7dffffffffffffd7cffd7bffffffffffffd7a))
        (.node (.leaf 0xfffff168cffffff14bfffffff41ffffffffffd06) (.leaf 0)))
    let t6 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc30ffc2f0b82dfffff0b02bfffff0a829)
         (.leaf 0xfffffffd35fffff4d045ffd33ffffffffff4cbff))
        (.node
         (.leaf 0xfffff2fbfffffff2f7fffffff2f3fffffffffcbb)
         (.leaf 0xfffff67bfffffffffd9dfffffffd9cfffff66fff)))
       (.node
        (.node
         (.leaf 0xfffffffc78fffff1dffffffffffc76fffffffc75)
         (.leaf 0xfffff5c3ffffd6ffffffffd6effffffffff5b7ff))
        (.node (.leaf 0xffcfaffffffffff3e7fffffff3e3fffffff3dc02) (.leaf 0)))
    let t7 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc56fffff157fffffffffc54fffff14fff)
         (.leaf 0xfffffffd50ffd1effffffffff53ffffffffffd4e))
        (.node (.leaf 0xfffffffcdafffff333ffffcd9ffffffffffffcd8) (.leaf 0)))
       (.node
        (.node
         (.leaf 0xfffff277fffffffffc9cfffff26c9afffffffc99)
         (.leaf 0xffd87ffd7ffffffffc96fffffffd86fffffffd85))
        (.node (.leaf 0xfffffffd15ffd14ffffffffffffd13fffff09c1e) (.leaf 0)))
    let t8 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffffffffff0340cffc0bffffffffffffc0a)
         (.leaf 0xfffff48ffffffffffd22ffd214811ffffff47bff))
        (.node
         (.leaf 0xffcab24ffffffff0abfffffffffcaaffca9fffff)
         (.leaf 0xfffff643fffffffffd8ffffffffd8efffffffd59)))
       (.node
        (.node
         (.leaf 0xfffff19464fffff18c62fffffffc07fffff187ff)
         (.leaf 0xfffffffd5cffd5bffffffffffffd5afffffffd59))
        (.node (.leaf 0xfffffffce6fffff397fffffffffce4fffff38fff) (.leaf 0)))
    let t9 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc3ffffff0fbfffffff0f7fffffff0f3ff)
         (.leaf 0xfffff4fc45ffd3effffffffff4f7fffffff4f3ff))
        (.node
         (.leaf 0xfffffffcc8fffffffcc7fffff31bfffffff05bff)
         (.leaf 0xfffff6a3ffffc0701ffffffffffda7fffffffda6)))
       (.node
        (.node
         (.leaf 0xfffffffc87fffff21bfffffffffc85fffffffc84)
         (.leaf 0xffc1cfffffffced01ffffffffffd79fffff5e3ff))
        (.node (.leaf 0xffd0501fffffd04ffffffffffffd03fffff40802) (.leaf 0)))
    let t10 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc28fffff09fffffc2609424fffff08fff)
         (.leaf 0xffc69fffffffd31fffffffd30ffffffffff4bfff))
        (.node
         (.leaf 0xffcbafffffffcb9ffffffffff01fffffcb8ffcb7)
         (.leaf 0xfffffffd9afffff667fffffff137ffffd98fffff)))
       (.node
        (.node
         (.leaf 0xffc74ffffffffffffc73fffffffc72fffff1c7ff)
         (.leaf 0xfffffffd6cfffffffd6bfffffffd6afffffffd69))
        (.node (.leaf 0xfffffffcf6fffffffcf5ffcf4ffffffffffffcf3) (.leaf 0)))
    let t11 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff14851fffff14045fffff13fffffc4efffff)
         (.leaf 0xfffffffcb7fffffffd4dffd4cffffffffffffd4b))
        (.node (.leaf 0xfffffffcd7fffffffcd6ffc4fffffffffff357ff) (.leaf 0)))
       (.node
        (.node
         (.leaf 0xfffff263fffffffffc97fffffffc96ffc95fffff)
         (.leaf 0xfffffffd84fffffffd83fffff403ffffca4fffff))
        (.node (.leaf 0xfffff44bfffffff447fffffff443fffffff43fff) (.leaf 0)))
    let t12 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc1c06fffffc1a067fffffff06017fffff05815)
         (.leaf 0xfffff4abfffffff4a7ffffcfeffffffffffffd28))
        (.node
         (.leaf 0xfffff2cbffffcb101ffffffffffca0fffffffcb0)
         (.leaf 0xfffff65bffffd95ffffffffff653fffffff64fff)))
       (.node
        (.node
         (.leaf 0xfffff1b7fffffff1b3fffffff1affffffffffc6a)
         (.leaf 0xfffff593fffffff58ffffffffffd62ffc95ffd61))
        (.node (.leaf 0xfffff24fffffcecffffffffffffcebfffffffcea) (.leaf 0)))
    let t13 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff12bfffffff12448fffff11c46fffff117ff)
         (.leaf 0xfffff51ffffffff51bfffffffffd45fffffffd44))
        (.node (.leaf 0xfffffffccffffffffccefffff337ff01c9401fff) (.leaf 0xfffffffda4fffff6b7ff)))
       (.node
        (.node
         (.leaf 0xfffff23ffffffff1688efffff2341efffff233ff)
         (.leaf 0xffc02ffd7ffffff0c452fffff5fbffffd3701fff))
        (.node (.leaf 0xfffffffd0afffffffd09ffcb8fffffffd08fffff) (.leaf 0)))
    let t14 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc34ffffffffffffc33fffff0cbfffffff0c7ff)
         (.leaf 0xfffff01d38fffff28fff01d3701ffffffff4dbff))
        (.node
         (.leaf 0xfffff30bfffffffffcc1fffff303fffffffffcbf)
         (.leaf 0xffda2ffffffffff687fffffff683fffffffffd9f)))
       (.node
        (.node
         (.leaf 0xffc7fffc7efffff0e87dfffff1f07bfffff1e879)
         (.leaf 0xfffff31573ffd72ffffffffff5c7fffffffffcd0))
        (.node (.leaf 0xfffffffcfdfffff0ebfffffffffcfcfffffffcfb) (.leaf 0)))
    let t15 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff16802fffff167fffffff16045fffffffc57)
         (.leaf 0xfffffffd54fffff54ffffffffffd52fffffffd51))
        (.node (.leaf 0xffcdeffffffffff377fffffff373fffffffffcdb) (.leaf 0)))
       (.node
        (.node
         (.leaf 0xfffff28ca2fffff284a0fffff27c02fffff27bff)
         (.leaf 0xfffffffd8afffffffd89fffffffd61fffffffd88))
        (.node (.leaf 0xfffffffd19fffffffd18fffffffd17fffffffd16) (.leaf 0)))
    .node
     (.node (.node (.node t0 t1) (.node t2 t3)) (.node (.node t4 t5) (.node t6 t7)))
     (.node (.node (.node t8 t9) (.node t10 t11)) (.node (.node t12 t13) (.node t14 t15)))
  acceptDepth := 1
  acceptTree :=
    .node
     (.leaf 0x2a02a020202c1980300a4100403800140c22d002a0084cc318c5c10306aca1e8)
     (.leaf 0x110300530830004220080124004000868070001100a0)

end

end Papers.arxiv_2409_20341
