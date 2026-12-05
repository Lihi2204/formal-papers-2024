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
# Cosmological Step Certificates (Day 3)

Kernel-verified `CosmoStepCert` inclusion proofs for Day 3
of Section 3.3 of `arXiv:2409.20341`.

## Main results

- `cosmoStep_3_sound`: atomic factors of `audioactive u` for `u ∈ D_2` lie in `D_3`.
-/

namespace Papers.arxiv_2409_20341

public section

private abbrev nd := NatTree.node
private abbrev lf := NatTree.leaf
private def cosmoCert3P0 : Bucket4Set where
  depth := 7
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 856277115
  c2 := 1344417025
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd (nd (lf 0x4504d) (lf 0x3c4403c47c)) (nd (lf 0x410711447a1441111c13) (lf 0x1c84c)))
       (nd
        (nd (lf 0x418532544f0d462) (lf 0x1c8631884c0903e))
        (nd (lf 0x24c561847a1841115c13) (lf 0x1d81a1c41b0907909010)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x2484e1080f05081) (lf 0x1d4121c82d15c1814882))
        (nd (lf 0x4108a) (lf 0x4145811c3c1083d05460)))
       (nd
        (nd (lf 0x4601d388761600e) (lf 0x38469414621045409c3f))
        (nd (lf 0x3c47a1083310419) (lf 0x4108324c1615c3c1483d)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x384091085d0181a00001) (lf 0x388161d4601d04614467))
        (nd (lf 0x49037258530601d05038) (lf 0x2502c1d43209042)))
       (nd
        (nd (lf 0x1485d) (lf 0x45c2915c0b09c18))
        (nd (lf 0x41426410513c42a0508a) (lf 0x49847384201cc5010474)))
    let t3 : NatTree :=
      nd
       (nd (nd (lf 0x1d06f) (lf 0x15c2700c0f)) (nd (lf 0x5c390546e) (lf 0x41c804105e3a01d0d426)))
       (nd (nd (lf 0x39c2738828) (lf 0x3dc271c8311488609426)) (nd (lf 0) (lf 0x504a)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x11c27108280902e05c65) (lf 0x4884c05024))
        (nd (lf 0x410573dc0b3880f) (lf 0x3dc183c8823c4663883d)))
       (nd
        (nd (lf 0x1c422144770901741c39) (lf 0x39c18384191442a1201d))
        (nd (lf 0x3dc593e00e05455) (lf 0x48c16250491d43505462)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x410380504d00402) (lf 0x3c83d05c25))
        (nd (lf 0x1c8411842a1447c10816) (lf 0x2584724448104090a00e)))
       (nd
        (nd (lf 0x1d0230904d01c0400805) (lf 0x10420))
        (nd (lf 0x3c41139c131481605071) (lf 0x4181a0547e)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d8531d08805c80) (lf 0x4146e414441d02c))
        (nd (lf 0x42808054870506d) (lf 0x10031d04d18885)))
       (nd
        (nd (lf 0x4104a2501c) (lf 0x1d47b))
        (nd (lf 0x418473dc3c1c8780d484) (lf 0x254641c46b11c59)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x2581a2441b148760d847) (lf 0x414603dc7d39c3c1c414))
        (nd (lf 0x3e05c3c85d1d00d) (lf 0x4143241081)))
       (nd
        (nd (lf 0x410103885d3844305051) (lf 0x4546041c4b0e80809475))
        (nd (lf 0x4205c1c42b10469) (lf 0x1d06c10876098470507f)))
    let t8 : NatTree :=
      nd
       (nd
        (nd (lf 0x45c1809462) (lf 0x4200e3c8611484c05458))
        (nd (lf 0x19c271882815c59) (lf 0x3c419388851601d05010)))
       (nd
        (nd (lf 0x148281047a1041105083) (lf 0x4600e38833))
        (nd (lf 0x41c253c80f1084c) (lf 0x4104d4947b384541d44f)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c470248344581a1200e) (lf 0x3dc1338466))
        (nd (lf 0x410241d42605853) (lf 0x41c651c84e14420)))
       (nd
        (nd (lf 0x414553c873) (lf 0x1cc161043a))
        (nd (lf 0x11c18098530901f) (lf 0x450171440911c0b)))
    let t10 : NatTree :=
      nd
       (nd (nd (lf 0x144401205c1044305c31) (lf 0)) (nd (lf 0x3842a11c7d) (lf 0x458474107f05c5f)))
       (nd
        (nd (lf 0x410891605c) (lf 0x1d42f1d4211d01505042))
        (nd (lf 0x15c7d0140a) (lf 0x3c8861d46a)))
    let t11 : NatTree :=
      nd
       (nd (nd (lf 0x49412414874106d38474) (lf 0x4605c1446905426)) (nd (lf 0) (lf 0x9c29)))
       (nd (nd (lf 0x4843609068) (lf 0x3c4672442b0505e)) (nd (lf 0x1c445) (lf 0x3c8854543205030)))
    let t12 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c42005c4b) (lf 0x49023454260943b))
        (nd (lf 0x3a00e1c45a0981a) (lf 0x4942641030)))
       (nd
        (nd (lf 0x3c40939c0b24c500581a) (lf 0x488413c8161d049))
        (nd (lf 0x41c5f0a01d09452) (lf 0x1d4643843a1c4360d042)))
    let t13 : NatTree :=
      nd
       (nd
        (nd (lf 0x4201d4147e1cc561042a) (lf 0x3884c1d8471c4480200e))
        (nd (lf 0x3c8283847a3c4771d05b) (lf 0x680841c311c834)))
       (nd
        (nd (lf 0x1d072) (lf 0x3c84c0600e))
        (nd (lf 0x484224104205057) (lf 0x3e01d254351d03709412)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0x5432) (lf 0x14833144191088509c07))
        (nd (lf 0x3c8761c40c1486109484) (lf 0x3c4690a05c)))
       (nd (nd (lf 0x1480f09432) (lf 0x148850605c)) (nd (lf 0x4503e) (lf 0x4906c1d01c09460)))
    let t15 : NatTree :=
      nd
       (nd (nd (lf 0x3841139c591c456) (lf 0xa808)) (nd (lf 0x1046605089) (lf 0x248631447005847)))
       (nd
        (nd (lf 0x4846b3c833458533a05c) (lf 0x4887805444))
        (nd (lf 0x39c7d144660900645c3f) (lf 0x1c81e148730d0790d010)))
    nd
     (nd (nd (nd t0 t1) (nd t2 t3)) (nd (nd t4 t5) (nd t6 t7)))
     (nd (nd (nd t8 t9) (nd t10 t11)) (nd (nd t12 t13) (nd t14 t15)))

private def cosmoCert3P1 : Bucket4Set where
  depth := 9
  isEmpty := false
  entryBits := 35
  entryMask := 0x7ffffffff
  c1 := 2072759803
  c2 := 1197201177
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd
        (nd (lf 0x19d73a0e40dca170c4195ce839023285c31) (lf 0xb5285c31))
        (nd (lf 0x1f373a0e43a8a170c45f142e188010c108a) (lf 0xbf73a0e4140a170c41224e42601049c84c)))
       (nd (nd (lf 0x20a2a190010c1c25) (lf 0x3ffaa5049)) (nd (lf 0) (lf 0x6ba5853)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0xdc10a0841b0e51064301ca20c81910d847) (lf 0x1e173b08e2f46240f83404282104d18903e))
        (nd (lf 0x11973b08e2ac62706001de4420802c38885) (lf 0x789ca20c8010c1c4b)))
       (nd (nd (lf 0xc9189c18) (lf 0x10c205c)) (nd (lf 0xbd189c18) (lf 0x3ff2c1462)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ff96102e05c285083) (lf 0xfe21201d))
        (nd (lf 0x26ca1420c3b1ca41e81b285083) (lf 0x1910d079)))
       (nd
        (nd (lf 0x1ff960e25823085c31) (lf 0x15e50a08426ca141083594282101b285042))
        (nd (lf 0x170a141082814282101eb9d42f) (lf 0x1d450a084312e750bc5f142821068085c31)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x7e8c4c238010c1010) (lf 0x19d73b0341eae76068195cec0d0010c1462))
        (nd (lf 0x7feb1a8c418462611c5fdcec0d05fb9d81a) (lf 0x7feb1a0203ec8480747cdcec0d01c398411)))
       (nd
        (nd (lf 0x1ffd5221587828546e) (lf 0x224848074232c4a3102e589462))
        (nd (lf 0x1ff960e12bff1c5c3f) (lf 0x7ff54a8c8ffda621303690900e802c38420)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x7cdce4188b2210469) (lf 0xffda610445fdce41885fb9c831))
        (nd (lf 0x641cb0070c4b9c831) (lf 0x33ae720c43d5ce418832b9c831)))
       (nd (nd (lf 0x34042a22006ba5464) (lf 0xf5ce41680a085444)) (nd (lf 0x6ba442b) (lf 0)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x7feb1d010314e511f00465ee3e802c38409))
        (nd (lf 0x2c39c59) (lf 0x301ca23e0010c2808)))
       (nd
        (nd (lf 0x7f9cb0070ff394882) (lf 0x1ffd52c29802c39c18))
        (nd (lf 0) (lf 0x1907291042d0e522080e1cc426008cbdc3c)))
    let t6 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x119624108172c4821004145847)) (lf 0))
       (nd
        (nd (lf 0x1ff9614040010c104d) (lf 0x1154ec0d008cbc440))
        (nd (lf 0x4fa9d81a) (lf 0x35ce40f00414601d)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0xd2189c29) (lf 0x33ae7416c3e0c4e1487ab9d05b))
        (nd (lf 0xc231385217ee7416c0465e233008c94419) (lf 0x7fe9910822ac6270a4318c4e1485b189c29)))
       (nd
        (nd (lf 0xd242403a15ce511a40e90900e80521201d) (lf 0x1de42403a38c8480745b90900e80b21201d))
        (nd (lf 0x3a8a151105f142a220a421201d) (lf 0x19450a0fe17884807428142a2201221201d)))
    let t8 : NatTree :=
      nd
       (nd
        (nd (lf 0x1f373a8643a46270a4648c4e1481c39842a) (lf 0))
        (nd (lf 0x56142840804145c3f) (lf 0x3ff1c5847)))
       (nd
        (nd (lf 0x7fe38c03a3d0e510a85a1ca21502039442a) (lf 0xba39442a))
        (nd (lf 0x1fe7288542fee750c8035d260b004145017) (lf 0x1ff96100710939442a)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0x1b842518823b4a23d003bc8878) (lf 0x541cae09834395c13))
        (nd (lf 0x65109462) (lf 0x675cea190010c1460)))
       (nd
        (nd (lf 0x3c2e740dc5c5ce81b81910d462) (lf 0x675ce81b81910d010))
        (nd (lf 0x5fb9d037) (lf 0x3ff69847a)))
    let t10 : NatTree :=
      nd
       (nd
        (nd (lf 0x24420854070e620a00465ee0c0010c1432) (lf 0x42084110c5e1082218010c200e))
        (nd (lf 0x9a3138300d462706018908221821189c18) (lf 0x18642088629c84110c268c4c29803bc9426)))
       (nd
        (nd (lf 0x210e520a03d9ca23382c394828) (lf 0x6d1ca4140c039601d))
        (nd (lf 0x1767290502bca15188519ca4140cb394828) (lf 0x109394828)))
    let t11 : NatTree :=
      nd
       (nd (lf 0) (nd (lf 0x7ff54a89effcb040907b142a310ab189432) (lf 0x2c3885d)))
       (nd
        (nd (lf 0xc9189432) (lf 0x108c4a1901049d06c))
        (nd (lf 0xbd189432) (lf 0x1a48410a82c908215008cbe00e)))
    let t12 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ffb4c215080285057) (lf 0x1ec50a0ae318a1415c6114282b806ba544f))
        (nd (lf 0xab18981a) (lf 0x2d4a1415c1694282b80414605c)))
       (nd
        (nd (lf 0x3246260683288482104769442a) (lf 0x4109412))
        (nd (lf 0x3fce570f05e8c4c0d07269442a) (lf 0x6e109042)))
    let t13 : NatTree :=
      nd
       (nd
        (nd (lf 0x3348481703c90902e0010c1071) (lf 0x7fe5820bc38c8481706190902e04fa9d01c))
        (nd (lf 0xffd325099ff8e2a19008cbdc27) (lf 0xca2120d01788481701154e80e0010c201d)))
       (nd
        (nd (lf 0x7ff54982cffd63611dff8e302e068085455) (lf 0x1049c422))
        (nd (lf 0x4610a8aa025271088035ce8068010c1847) (lf 0)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0x18450b0342b0a151543f142c0d050285455) (lf 0xc850b034170a1606827d4ea1a8010c1038))
        (nd (lf 0x1ae50a8aa1196241e41b942a2a823285455) (lf 0x16a50a8aa26ca160681154ea1a81b28581a)))
       (nd
        (nd (lf 0x7fe58403a13ea7112023b4a41402f694828) (lf 0))
        (nd (lf 0x18aa711200c887404008cbc477) (lf 0x1ffac683c81c39847a)))
    let t15 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x1ffa6443c002c38833)) (lf 0))
       (nd
        (nd (lf 0x1f373a08c0232f20580161ce3e8010c105e) (lf 0x912740dc0824e81b803bc846b))
        (nd (lf 0) (lf 0x32b9d046)))
    let t16 : NatTree :=
      nd
       (nd
        (nd (lf 0xd872b830180e570600c886a13008cbc411) (lf 0x22a9c834))
        (nd (lf 0x17672b83028ce57060439cae0c04fa9c834) (lf 0xf1395c18)))
       (nd (nd (lf 0) (lf 0x3ffaa4c50)) (lf 0))
    let t17 : NatTree :=
      nd
       (nd
        (nd (lf 0x13650d0101aca1a020195cea1901b286808) (lf 0x1c9a5709c3154ec23829286808))
        (nd (lf 0x17c50d0101f8a1a02027d4ec23847695c27) (lf 0xbf73a864170a1a02028143404008cbc83d)))
       (nd
        (nd (lf 0x1ffb4ce138c4b9c445) (lf 0x1ffa64a3d832b9c445))
        (nd (lf 0x1224e21b01049c436) (lf 0x7cdce222802c3a01d)))
    let t18 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x1154e20d81049d847))
        (nd (lf 0x328a1720027d4e20d80949d847) (lf 0xac285c80)))
       (nd
        (nd (lf 0x4208420cc5e108419806b9c40c) (lf 0x1e44210662688420cc3b8c481f05e210833))
        (nd (lf 0x1c642106630c8420cc5390841987f210833) (lf 0x19a4210662e48420cc3c908419831210833)))
    let t19 : NatTree :=
      nd
       (nd
        (nd (lf 0x3e6e751805e8c480b808cbc419) (lf 0x6628600e))
        (nd (lf 0xc228600e) (lf 0x328a18038648c480b832b9d460)))
       (nd
        (nd (lf 0x17884702c09108e05806ba484e) (lf 0xa4211c0b))
        (nd (lf 0xda4238161a484702c05043404005211c0b) (lf 0x1c64238162dc84702c3404340400b211c0b)))
    let t20 : NatTree :=
      nd
       (nd (nd (lf 0x8cbc469) (lf 0)) (nd (lf 0) (lf 0xf439484c)))
       (nd
        (nd (lf 0x1f373b0a62e48421743a90842e803bc947b) (lf 0))
        (nd (lf 0x10c1487) (lf 0x3ff1c5c18)))
    let t21 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x10939484c)) (lf 0))
       (nd
        (nd (lf 0x15072902c180e520581a1ca40b004109006) (lf 0xba394816))
        (nd (lf 0x3d462509863942c23857394816) (lf 0xfd189426)))
    let t22 : NatTree :=
      nd
       (nd
        (nd (lf 0x7ff54909c424e5709c789cae13871395c27) (lf 0xff395c27))
        (nd (lf 0x16872b84e2a0e5709c101cae13808c95c18) (lf 0x6ba4c50)))
       (nd
        (nd (lf 0x3f14302e01c399c27) (lf 0x3c14302e05c28605c))
        (nd (lf 0x2928605c) (lf 0x4d94302e01b28605c)))
    let t23 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0xbd189853))
        (nd (lf 0x15631387e1dc6270fc2b9cae058010c1089) (lf 0xffc716068648c4e1f808cbc47c)))
       (nd
        (nd (lf 0x77189853) (lf 0xffcb0521c7cdcec23889210816))
        (nd (lf 0x558c480b832b9d847) (lf 0xe173b08e13462405c1a8c480b821189017)))
    let t24 : NatTree :=
      nd
       (nd
        (nd (lf 0x1049d023) (lf 0x141082100010c104a))
        (nd (lf 0) (lf 0x2527408c0161c20c8010c1c31)))
       (nd (nd (lf 0x32884a2902a394440) (lf 0x3ff1c5017)) (nd (lf 0) (lf 0x1ff960e2f867394440)))
    let t25 : NatTree :=
      nd
       (nd
        (nd (lf 0x15e50c03a26ca180743594300e81b28601d) (lf 0x7e285071))
        (nd (lf 0x3d8a180747514300e8be28601d) (lf 0x1747288cc170a180742814300e8010c1024)))
       (nd
        (nd (lf 0xffcb070e45a942818008cbc828) (lf 0x10650b08e0dca140c059942c23807285847))
        (nd (lf 0x56142818050285030) (lf 0x3e8a1611c751428180be285030)))
    let t26 : NatTree :=
      nd
       (nd (nd (lf 0x1ffa64235803bc906c) (lf 0x1ffa6460b0010c1c5f)) (nd (lf 0xc5395c7d) (lf 0)))
       (nd
        (nd (lf 0x1ee4208a829c841150339cae1e008cbc42a) (lf 0x7ff5490c63c4e570f07790822a06f210454))
        (nd (lf 0x22c8411503288481702a395c3c) (lf 0x641cae1e0b4395c3c)))
    let t27 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ff960e188fe210454) (lf 0x7fe9928243ec84702c34042818008cbdc13))
        (nd (lf 0x1a210885) (lf 0x7fe5820943bc84702c118428180010c1c39)))
       (nd
        (nd (lf 0x7990823a07828505e) (lf 0x4208411505c90823a062a9d049))
        (nd (lf 0x2084208a822484702c27d4e82480a08601d) (lf 0)))
    let t28 : NatTree :=
      nd
       (nd
        (nd (lf 0x18450a0da2b0a150c832142a1905c285432) (lf 0x61142a19046589426))
        (nd (lf 0x4d942a1901b285432) (lf 0x2d589426)))
       (nd
        (nd (lf 0x3ff58d426) (lf 0x26ca151f80d942a3f00414581a))
        (nd (lf 0x2e142a3f0010c1426) (lf 0x7e28547e)))
    let t29 : NatTree :=
      nd
       (nd
        (nd (lf 0x17a31284c184625098268c4a13008cbc47a) (lf 0x1ffa6483605b189426))
        (nd (lf 0x7c189426) (lf 0x312e741bc350c4a13006ba4863)))
       (nd (nd (lf 0) (lf 0xaf285c65)) (nd (lf 0x3e6e741344d942e32829285458) (lf 0)))
    let t30 : NatTree :=
      nd
       (nd
        (nd (lf 0x2fee711682fdce22d003bc9412) (lf 0xf9b9c45a))
        (nd (lf 0x33ae711683d5ce22d032b9c45a) (lf 0)))
       (nd
        (nd (lf 0) (lf 0x300e52058020a2e0c002c38469))
        (nd (lf 0xf518904d) (lf 0x7e8c48268bd18904d)))
    let t31 : NatTree :=
      nd
       (nd
        (nd (lf 0x38c84716461908e2c8a4210409) (lf 0x1644208122088410243c908e2c812210409))
        (nd (lf 0x2f108e2c80b210409) (lf 0x1124208121b484102434908204805210409)))
       (nd
        (nd (lf 0x2104238302f084706013884a1d808cbc467) (lf 0x7fe9910983c88470604d108e0c05e211c18))
        (nd (lf 0x7fe38a84c38c84706053908e0c07f211c18) (lf 0x6242383001ae7508401de460b002c38443)))
    let t32 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ffd5241a002c39c27) (lf 0x1ffb4c4428ba39480f))
        (nd (lf 0x1eb9c414) (lf 0x3ff2c1432)))
       (nd
        (nd (lf 0xae7288120cae7614c0f5cec29808cbe05c) (lf 0x312e7614c301cae2c847694885))
        (nd (lf 0x1923140b82e8e510245210821503021042a) (lf 0xc07288120d0e510240d1082150b621042a)))
    let t33 : NatTree :=
      nd
       (nd
        (nd (lf 0x7ff54b08e3ec84704c37043404003bc884c) (lf 0x1a484704c2b9ca43b01d211c13))
        (nd (lf 0x7f108e09812211c13) (lf 0xa4211c13)))
       (nd
        (nd (lf 0x84394470) (lf 0x9c42611c0465e439806ba502c))
        (nd (lf 0x5d9ca2380a3394470) (lf 0)))
    let t34 : NatTree :=
      nd
       (nd (nd (lf 0x3ffaa441b) (lf 0x8cbc886)) (nd (lf 0xf0b9d47b) (lf 0)))
       (nd
        (nd (lf 0x2e48420a05c90820c81d210828) (lf 0x7d1428268f3210828))
        (nd (lf 0x19a42083231ca141345994282688328504d) (lf 0x2c88420a00d108414002c38816)))
    let t35 : NatTree :=
      nd
       (nd (nd (lf 0x4769484c) (lf 0)) (nd (lf 0x7269484c) (lf 0)))
       (nd
        (nd (lf 0xae72882213ea75190232c48080cb394411) (lf 0x109394411))
        (nd (lf 0x1b472882218aa7519027d4e21582d589010) (lf 0x178841064421ca20882c394411)))
    let t36 : NatTree :=
      nd
       (nd (nd (lf 0x2c3843a) (lf 0x3ffaa502c)) (nd (lf 0) (lf 0x3b1ca21000a085c25)))
       (nd (nd (lf 0x3ff2c1c80) (lf 0x2c3a00e)) (lf 0))
    let t37 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d450a8c42f8a151885a1ca42602039484c) (lf 0x2e8e521302e142a31050285462))
        (nd (lf 0x7f9ca426007285010) (lf 0x13650a8c41aca151880d942a3101049d47b)))
       (nd
        (nd (lf 0xffcb0719433142828806ba441b) (lf 0))
        (nd (lf 0xf8210828) (lf 0x13ea7614c232c540402e58a808)))
    let t38 : NatTree :=
      nd
       (nd
        (nd (lf 0x4d942e2581b285c4b) (lf 0x648c50070ab18a05c))
        (nd (lf 0x1ae50b862308a1712c3b8c502e066285c4b) (lf 0xc850b896170a1712c0d10823d0010c1c80)))
       (nd (nd (lf 0x6ba4834) (lf 0x7b1428210ab18a00e)) (lf 0))
    let t39 : NatTree :=
      nd
       (nd
        (nd (lf 0x15850b86228ce510443e0c4826850285c25) (lf 0x17c50b84a2f08411505d9ca20886a18904d))
        (nd (lf 0x849ca44285b18904d) (lf 0xc231209a134624134232c4a420010c1c65)))
       (nd
        (nd (lf 0x37042a31006ba5847) (lf 0x68085462))
        (nd (lf 0x7feb1a9081ece571640e1cc442804145426) (lf 0x16a50a11411da5104417b4a208808cbc882)))
    let t40 : NatTree :=
      nd
       (nd
        (nd (lf 0x75143404077189460) (lf 0x5e8c4a3004d189460))
        (nd (lf 0) (lf 0x1ff960a3f0f6286808)))
       (nd (lf 0) (nd (lf 0) (lf 0x1ff960836878286808)))
    let t41 : NatTree :=
      nd
       (nd
        (nd (lf 0x1a4842130318c500e85921084c) (lf 0xffd32108856142c0d0ab18a01d))
        (nd (lf 0x2908421303c142c0d03021084c) (lf 0x16c4210982bca1a0200d10842601221084c)))
       (nd
        (nd (lf 0x1e173a8242e2e75048195ce82682a394861) (lf 0x1e173a09a33ae75048465ce826870b9d04d))
        (nd (lf 0x1d231403a328a16068648c500e85fb9d412) (lf 0x1ffd5262b067394861)))
    let t42 : NatTree :=
      nd
       (nd
        (nd (lf 0x87394419) (lf 0x7f9ca20c8010c106d))
        (nd (lf 0x5d9ca20c829285038) (lf 0x519ca20c802c3a05c)))
       (nd
        (nd (lf 0x1622128ea28ce520cc439ca419865109475) (lf 0xf1394833))
        (nd (lf 0x10c147e) (lf 0x168729066210e520cc361ca419860394833)))
    let t43 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x1ffa6481b84fa9d44f)) (nd (lf 0x5a1ca20c884394419) (lf 0)))
       (nd
        (nd (lf 0x17a31401c1346280381a8c500702118a00e) (lf 0x9a3128640d46250c8561428250010c1458))
        (nd (lf 0x300e5702c541cae05860395c0b) (lf 0x5d1cae05876395c0b)))
    let t44 : NatTree :=
      nd
       (nd
        (nd (lf 0xb631403a0a08420f401de4211002c38466) (lf 0x15850c01c190a18038308c500e85c28600e))
        (nd (lf 0x690c500e808cbe01d) (lf 0x26ca180383e0c500e81b28600e)))
       (nd
        (nd (lf 0x17a31308e210e521747a8c4c2384d189847) (lf 0x5b189847))
        (nd (lf 0x1767290ba28ce521743e0c4c23806ba5049) (lf 0x2b9ca41406a189847)))
    let t45 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x33142c29846589847)) (nd (lf 0x1910d484) (lf 0x16ac4c23829285853)))
       (nd
        (nd (lf 0x7c108208808c94833) (lf 0x1644208221eae751a83154e60b01a210411))
        (nd (lf 0x17ee751a827d4e60b0010c1030) (lf 0x1d210411)))
    let t46 : NatTree :=
      nd
       (nd
        (nd (lf 0x1644210ec1e484106413885404003bc9037) (lf 0x1c642083229c8410643f90820c86510a808))
        (nd (lf 0x2104208322f084106437085404066285460) (lf 0x1e4420832268841065ff96081800410a808)))
       (nd (nd (lf 0) (lf 0x1049cc16)) (nd (lf 0x949cc16) (lf 0)))
    let t47 : NatTree :=
      nd
       (nd (nd (lf 0x6ba4c56) (lf 0x1388480f802c39c3c)) (lf 0))
       (nd
        (nd (lf 0x541ca2048a421080f) (lf 0x1807288120912750480910840781049d412))
        (nd (lf 0) (lf 0x6921080f)))
    let t48 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x35d280e004109c07))
        (nd (lf 0x9a3130340d4626068108c4c0d00414504d) (lf 0x209390f00105170a401de421b002c3847a)))
       (nd (lf 0) (nd (lf 0x1ff96082b8ac285487) (lf 0x65142a4384fa9cc50)))
    let t49 : NatTree :=
      nd
       (nd
        (nd (lf 0x15850b8960488411980161c22a0010c1455) (lf 0x521082330010c181a))
        (nd (lf 0x69210466) (lf 0)))
       (nd
        (nd (lf 0x17672c01c28ce58038439cb00706739600e) (lf 0xf139600e))
        (nd (lf 0x2a39600e) (lf 0x16872c01c210e58038361cb00706039600e)))
    let t50 : NatTree :=
      nd
       (nd (nd (lf 0x465e4078010c1057) (lf 0x785ce8440cd211c7d)) (lf 0))
       (nd
        (nd (lf 0) (lf 0x4d108e1e008cbdc59))
        (nd (lf 0x3ff2c1455) (lf 0xffcb060683a908e1e008cbc409)))
    let t51 : NatTree :=
      nd
       (nd
        (nd (lf 0xd650b8ca06ca17194035d22240010c1853) (lf 0))
        (nd (lf 0x1ec50b8ca3a8a171945f142e32808cbc876) (lf 0x1ec50a112170a1719428142e32803bc9847)))
       (nd (nd (lf 0x4a4ea13008cbc470) (lf 0)) (nd (lf 0x824ea13006ba5435) (lf 0)))
    let t52 : NatTree :=
      nd
       (nd (nd (lf 0x1910d042) (lf 0)) (nd (lf 0x161ce098010c1081) (lf 0x4fa9d02c)))
       (nd
        (nd (lf 0) (lf 0x7f9ca23b808cbc885))
        (nd (lf 0x7fe99308effc71614c641ca23b8b4394477) (lf 0)))
    let t53 : NatTree :=
      nd
       (nd (lf 0) (nd (lf 0x3ffaa501c) (lf 0x1ff8e3007002c3842a)))
       (nd
        (nd (lf 0xbb394833) (lf 0x23285030))
        (nd (lf 0x7f9ca4198b9211c18) (lf 0x6b94281800414503e)))
    let t54 : NatTree :=
      nd
       (nd
        (nd (lf 0xffda620a05888483401eb9cc50) (lf 0x1eb9d015))
        (nd (lf 0x7ff54a86affd3210d827d4e427008cbc420) (lf 0)))
       (nd
        (nd (lf 0x2c39c0b) (lf 0xf9b9d426))
        (nd (lf 0x195cea1301049c46b) (lf 0x7ff5488903c2e75098465cea13070b9d426)))
    let t55 : NatTree :=
      nd
       (nd (nd (lf 0x1ff8e2a30008cbc84c) (lf 0x3ff2c1081)) (nd (lf 0) (lf 0x2c38828)))
       (nd
        (nd (lf 0x15072c03a180e580741a1cb00e808c9600e) (lf 0x5d1cb00e87639601d))
        (nd (lf 0x5739601d) (lf 0)))
    let t56 : NatTree :=
      nd
       (nd
        (nd (lf 0x7cdce22b002c38876) (lf 0x8cbdc0b))
        (nd (lf 0x3c2e71158465ce22b070b9c456) (lf 0x1ff960821032b9c456)))
       (nd
        (nd (lf 0) (lf 0x18e50a84c2cca1509841942a13007285426))
        (nd (lf 0x3ff2c1083) (lf 0xfa285426)))
    let t57 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x1ff960a370ceb9d46a)) (nd (lf 0x3bc9023) (lf 0)))
       (nd
        (nd (lf 0xda42102c1a484205827d4e62b005210816) (lf 0x590840b002c3880f))
        (nd (lf 0x5210840b022a9cc56) (lf 0x16442102c2088420580910840b008cbc833)))
    let t58 : NatTree :=
      nd
       (nd
        (nd (lf 0x16c42384e26884709c09108e138010c1083) (lf 0x3f084709c52108e13830211c27))
        (nd (lf 0x34908e13859211c27) (lf 0x1f642384e3dc84709c67908e1382b211c27)))
       (nd
        (nd (lf 0x7ff54b034ffd634109ff8e281f062a9c863) (lf 0x2c38411))
        (nd (lf 0x10c1042) (lf 0x4fa9c863)))
    let t59 : NatTree :=
      nd
       (nd (lf 0) (nd (lf 0) (lf 0xbfb9d072)))
       (nd (nd (lf 0x10c146e) (lf 0x8cbc861)) (nd (lf 0x2c3883d) (lf 0)))
    let t60 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x78285c5f)) (nd (lf 0) (lf 0x849ca23d002c3884c)))
       (nd (nd (lf 0) (lf 0x5a1cae0c084395c18)) (nd (lf 0) (lf 0x3d9ca439804145460)))
    let t61 : NatTree :=
      nd
       (nd
        (nd (lf 0x26ca170e4301cb02e01b285c39) (lf 0x29285c39))
        (nd (lf 0x7fe5828881f8a170e43d9cb02e006ba581a) (lf 0x3fce57060629cb02e05c285c39)))
       (nd
        (nd (lf 0) (lf 0x10c1051))
        (nd (lf 0xffc71413475142e1280a085024) (lf 0x1ff8e2e14868085024)))
    let t62 : NatTree :=
      nd
       (nd (lf 0) (nd (lf 0x1d450a0482f8a140905c90821d07521043a) (lf 0x50285024)))
       (nd
        (nd (lf 0x21042401c2f08480380465e42e804145853) (lf 0x3c88480384d10900705e21200e))
        (nd (lf 0x1c642401c29c8480383f909007002c38474) (lf 0x2e48480383a90900703121200e)))
    let t63 : NatTree :=
      nd
       (nd
        (nd (lf 0x5fdce62b05fb9cc56) (lf 0x3e6e7315875142a2a80414600e))
        (nd (lf 0x33ae731583d5ce62b032b9cc56) (lf 0xffd32408c625ce62b0be285455)))
       (nd
        (nd (lf 0xc5394886) (lf 0x26ca141280d94282500949c841))
        (nd (lf 0xc850a094180e522182e1428250010c107f) (lf 0x308a141280824e4208010c1444)))
    nd
     (nd
      (nd
       (nd (nd (nd t0 t1) (nd t2 t3)) (nd (nd t4 t5) (nd t6 t7)))
       (nd (nd (nd t8 t9) (nd t10 t11)) (nd (nd t12 t13) (nd t14 t15))))
      (nd
       (nd (nd (nd t16 t17) (nd t18 t19)) (nd (nd t20 t21) (nd t22 t23)))
       (nd (nd (nd t24 t25) (nd t26 t27)) (nd (nd t28 t29) (nd t30 t31)))))
     (nd
      (nd
       (nd (nd (nd t32 t33) (nd t34 t35)) (nd (nd t36 t37) (nd t38 t39)))
       (nd (nd (nd t40 t41) (nd t42 t43)) (nd (nd t44 t45) (nd t46 t47))))
      (nd
       (nd (nd (nd t48 t49) (nd t50 t51)) (nd (nd t52 t53) (nd t54 t55)))
       (nd (nd (nd t56 t57) (nd t58 t59)) (nd (nd t60 t61) (nd t62 t63)))))

private def cosmoCert3Bad2 : Bucket4Set where
  depth := 2
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 67983911
  c2 := 515788645
  s1 := 17
  s2 := 19
  tree :=
    nd (nd (lf 0x38409) (lf 0x4145539c27)) (nd (lf 0x38454) (lf 0x41c314103038816))

private def cosmoCert_3 : CosmoStepCert where
  p0 := cosmoCert3P0
  p1 := cosmoCert3P1
  bad2 := cosmoCert3Bad2

private theorem cosmoCert_3_init :
    cosmoCert_3.p0.contains (packCosmo0 0 0 0) = true := rfl

private theorem cosmoCert_3_p0_c0 :
    checkRange (cosmoCert_3.p0.checkBucket (checkP0Entry cosmoDFA_2 cosmoDFA_3 cosmoCert_3))
      128 6 0 = true := rfl
private theorem cosmoCert_3_p0_c1 :
    checkRange (cosmoCert_3.p0.checkBucket (checkP0Entry cosmoDFA_2 cosmoDFA_3 cosmoCert_3))
      128 6 64 = true := rfl
private theorem cosmoCert_3_p0 :
    cosmoCert_3.p0.checkAll (checkP0Entry cosmoDFA_2 cosmoDFA_3 cosmoCert_3) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  exact checkRange_of_halves cosmoCert_3_p0_c0 cosmoCert_3_p0_c1

private theorem cosmoCert_3_p1_c0 :
    checkRange (cosmoCert_3.p1.checkBucket (checkP1Entry cosmoDFA_2 cosmoDFA_3 cosmoCert_3))
      512 6 0 = true := rfl
private theorem cosmoCert_3_p1_c1 :
    checkRange (cosmoCert_3.p1.checkBucket (checkP1Entry cosmoDFA_2 cosmoDFA_3 cosmoCert_3))
      512 6 64 = true := rfl
private theorem cosmoCert_3_p1_c2 :
    checkRange (cosmoCert_3.p1.checkBucket (checkP1Entry cosmoDFA_2 cosmoDFA_3 cosmoCert_3))
      512 6 128 = true := rfl
private theorem cosmoCert_3_p1_c3 :
    checkRange (cosmoCert_3.p1.checkBucket (checkP1Entry cosmoDFA_2 cosmoDFA_3 cosmoCert_3))
      512 6 192 = true := rfl
private theorem cosmoCert_3_p1_c4 :
    checkRange (cosmoCert_3.p1.checkBucket (checkP1Entry cosmoDFA_2 cosmoDFA_3 cosmoCert_3))
      512 6 256 = true := rfl
private theorem cosmoCert_3_p1_c5 :
    checkRange (cosmoCert_3.p1.checkBucket (checkP1Entry cosmoDFA_2 cosmoDFA_3 cosmoCert_3))
      512 6 320 = true := rfl
private theorem cosmoCert_3_p1_c6 :
    checkRange (cosmoCert_3.p1.checkBucket (checkP1Entry cosmoDFA_2 cosmoDFA_3 cosmoCert_3))
      512 6 384 = true := rfl
private theorem cosmoCert_3_p1_c7 :
    checkRange (cosmoCert_3.p1.checkBucket (checkP1Entry cosmoDFA_2 cosmoDFA_3 cosmoCert_3))
      512 6 448 = true := rfl
private theorem cosmoCert_3_p1 :
    cosmoCert_3.p1.checkAll (checkP1Entry cosmoDFA_2 cosmoDFA_3 cosmoCert_3) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_3_p1_c0 cosmoCert_3_p1_c1
  have h_0_1 := checkRange_of_halves cosmoCert_3_p1_c2 cosmoCert_3_p1_c3
  have h_0_2 := checkRange_of_halves cosmoCert_3_p1_c4 cosmoCert_3_p1_c5
  have h_0_3 := checkRange_of_halves cosmoCert_3_p1_c6 cosmoCert_3_p1_c7
  have h_1_0 := checkRange_of_halves h_0_0 h_0_1
  have h_1_1 := checkRange_of_halves h_0_2 h_0_3
  exact checkRange_of_halves h_1_0 h_1_1

private theorem cosmoCert_3_p2 :
    cosmoCert_3.bad2.checkAll (checkP2Entry cosmoDFA_2 cosmoCert_3) = true := rfl

private theorem cosmoCert_3_check :
    cosmoCert_3.check cosmoDFA_2 cosmoDFA_3 = true :=
  CosmoStepCert.check_of_parts cosmoCert_3_init cosmoCert_3_p0
    cosmoCert_3_p1 cosmoCert_3_p2

/-- Day-3 inclusion step: every atomic factor of `audioactive u` for
`u ∈ cosmoDFA_2` (`u ∈ DayOne`) is accepted by `cosmoDFA_3`. -/
theorem cosmoStep_3_sound (u v : List Sym)
    (hu : cosmoDFA_2.acceptsNat (u.map fun a ↦ a.toFin.val) = true)
    (hu_day : u ∈ DayOne) (hv : IsAtomicFactor v (audioactive u)) :
    cosmoDFA_3.acceptsNat (v.map fun a ↦ a.toFin.val) = true :=
  CosmoStepCert.sound cosmoDFA_2 cosmoDFA_3 cosmoCert_3 cosmoCert_3_check
    rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    u v hu hu_day hv

end

end Papers.arxiv_2409_20341
