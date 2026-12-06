module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.CertDefs

/-!
# Algorithm 1 Kernel-Checked Certificate Part 36 (`9090 ≤ b ≤ 9409`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`9090 ≤ b ≤ 9409`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_142 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9090 (packHex 0 [
                0x106dd8,
                0x63882360be6ebca00d8001eaa28100081ec308eb8b258092]))
              (.leaf 9091 0x2d6f2c07f51285560))
            (.node
              (.leaf 9092 (packHex 0 [
                0x100000000000001fc7b9e3ea0,
                0x92863780d95186706ce03d9a438200081cb2a7001b8661be]))
              (.leaf 9093 (packHex 0 [
                0x6000000000000798e7eb88c8671cc,
                0xe88745c22302a001fbf20e08036a956d09f5d47047f0001e,
                0x7040200119b90b00f1de31a440830036e2fe50c4ce42f210]))))
          (.node
            (.node
              (.leaf 9094 0x1c9b18ae4e82ba2fea)
              (.leaf 9095 (packHex 0 [
                0x400000000000000042248e9e96de3b670f6f603dc00f1,
                0xe8502003f7ed24bdefccda44c10200150492be5957eb337c])))
            (.node
              (.leaf 9096 (packHex 0 [
                0x20,
                0x6c072d432710a60ac0003041810004ed38c6fc928806c0]))
              (.leaf 9097 0x1ab933949fdf028f76))))
        (.node
          (.node
            (.node
              (.leaf 9098 0x10005c5657f17a7851f3e)
              (.leaf 9099 (packHex 0 [
                0x20,
                0x736239bf2eef9467254000e68201000389cf0c50ed0961e6])))
            (.node
              (.leaf 9100 (packHex 0 [
                0x6000000000058c5640aacefc2cc4bc486,
                0x5137206317c42302080898f42ae18f7c5ddb3f0c01f8004e,
                0xe050600302182b4404c26120c1060003704d68011c6ead46]))
              (.leaf 9101 (packHex 0 [
                0xc00000000000000219983756b5d600329de4e05240185,
                0x4608003b9c21453c8fa056041070002bd20c6fa93554a8a]))))
          (.node
            (.node
              (.leaf 9102 (packHex 0 [
                0x200000,
                0x528b684fa986c10ab8804a79b1a424c82861688020,
                0x9b0e40561574dbdac00021a182000a2f7734f124f7e85e]))
              (.leaf 9103 0x3e3b40436adfe1b844))
            (.node
              (.leaf 9104 (packHex 0 [
                0x80000000000054f39b4c8eda,
                0x5d49b380c1bc8a00c9c0ac44c3810009ab7cac4f10d0aa46]))
              (.leaf 9105 (packHex 0 [
                0x100000000000000048b19d,
                0x4a9c365f642b5f026600ad9230100049059804f9d3a46aa]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9106 0x100366acc009d8c17289a)
              (.leaf 9107 (packHex 0 [
                0x20,
                0x7ee5e9989232522540003b018100049e062d717fb7764e])))
            (.node
              (.leaf 9108 (packHex 0 [
                0x200000,
                0x95b090529e3d2ca0cb76b43f14a1a541720c47020,
                0xf4a86dadd1d6faeb40001961820004272156bbc1b771ae]))
              (.leaf 9109 0x21f8de4af4e150ad2)))
          (.node
            (.node
              (.leaf 9110 (packHex 0 [
                0x1000000000000000474d3e,
                0x7225bb14d3639eb02320096003010005fc49639b6c4418da]))
              (.leaf 9111 0x24dd4c71f234be446))
            (.node
              (.leaf 9112 (packHex 0 [
                0x54f753556cf181901dd00031000a4,
                0xa45020009cf4261dcd562a5041020005bc9351819a45ba76]))
              (.leaf 9113 (packHex 0 [
                0x20,
                0x1a7e810755ce6af9f78000fb220100022876045b0a05fbc6])))))
        (.node
          (.node
            (.node
              (.leaf 9114 (packHex 0 [
                0x20,
                0x39f48fd1f1dd44da7e4000cd220100067c5e805ce2a06990]))
              (.leaf 9115 0x39678ef82f1b528a4))
            (.node
              (.leaf 9116 (packHex 0 [
                0x20,
                0x1fd890a4e7b6686c0c0006182010002209278faaea0e070]))
              (.leaf 9117 0x100046761775d682515a2)))
          (.node
            (.node
              (.leaf 9118 (packHex 0 [
                0x20,
                0x1003e8dd6cfb2c248f0000bb62010003326de67efe7a8df6]))
              (.leaf 9119 (packHex 0 [
                0x20,
                0x18c2e7c7f2a8cbee0c0008962010003f28cbb3f0cd1ec1a])))
            (.node
              (.leaf 9120 (packHex 0 [
                0x2000000000002b257742c5f4a278d87c3ca0dc7,
                0x40a9e0cd2a7203800000000000097fbda37732b05d9ed61d,
                0xc786306760388d4386000000000000000549b6c1ff99ef68,
                0xfc128301f8007cb428502fb86f9351d3ee02b0c000897102,
                0x4882d294da548596f000097861000130022ca31b4b1d4,
                0x38208001eb70191d7f76beaf80880003a3d0608470c3954a]))
              (.leaf 9121 0x24f093a18da8b651e))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9122 (packHex 0 [
                0x800000000000029a5eff19e7,
                0x9401119142a68690704040e443810002183f9673b1c5e592]))
              (.leaf 9123 0x3aad36f9ef91cef9e))
            (.node
              (.leaf 9124 0x23e6954b8e6f5a3f0)
              (.leaf 9125 0x30002fec56ed13eff99e6)))
          (.node
            (.node
              (.leaf 9126 (packHex 0 [
                0x800000000003a1ce56d058f0,
                0x3f64bdb933ef8fc17d41f16c6401000385d64572bfb965e4]))
              (.leaf 9127 0xc697dc84000cbee6e))
            (.node
              (.leaf 9128 (packHex 0 [
                0x3000000000006e6ee32a67fc2285edc2a,
                0x6f531c228a42fab0c804145ec1f1fa54ec280d9401b8003f,
                0x5c5020004cf9058d672d3fb9410300029ebe9195c3ba8be6]))
              (.leaf 9129 0x1d8dd1cc4469ee347a))))
        (.node
          (.node
            (.node
              (.leaf 9130 (packHex 0 [
                0x800000000000ec957d7f532a,
                0x93767769b92f8d1125c142160401000518b1a5b99f4bc010]))
              (.leaf 9131 (packHex 0 [
                0x800000000001fbdc92c7baad,
                0x166ffed898f18e31490184e9c401000ff515909f735f8ffc])))
            (.node
              (.leaf 9132 (packHex 0 [
                0x200000000000000255bf08,
                0x5e945576f9f839d02fe00fb76302000201ddf5110bf81b16]))
              (.leaf 9133 0x30004720f7f6b11c45b1e)))
          (.node
            (.node
              (.leaf 9134 0x273711aa47172e35e)
              (.leaf 9135 (packHex 0 [
                0xc000000000000044e0322ebecc,
                0x8d0280ed56c1440096bd0c080017d4e1baf9f70b3340000d,
                0x8840400098c28c0cf0657fee008300025e96783c18f04fd8])))
            (.node
              (.leaf 9136 0xb612c791550fbc676)
              (.leaf 9137 0x4df50ecb8acabb73e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9138 (packHex 0 [
                0x20,
                0x1289c42a75ba7b663a8000d3620100039b77e1793883467c]))
              (.leaf 9139 0x106482760f346fb5d6))
            (.node
              (.leaf 9140 (packHex 0 [
                0x23b16b,
                0x1c7c3572da2e4a6011e0030cc282000250205c1932a8f6da]))
              (.leaf 9141 (packHex 0 [
                0x18000000000000127e1b10e2d,
                0xbb809e56ccc087708500560f638300021c939fa8697eb890]))))
          (.node
            (.node
              (.leaf 9142 0x205020be6b078fb18)
              (.leaf 9143 (packHex 0 [
                0xa0000000000000,
                0x960afc3c9512f3847b4124e18419300d8b08e11d37c639da,
                0x1c89a404b0804c800da18a0c004c2395b7e42a5733780006,
                0xdc30600132146859ff6fce7f01050002bcec7450fb550956])))
            (.node
              (.leaf 9144 (packHex 0 [
                0xc00000000000000cd258ab9e27,
                0x7ebd97988f40b200378b8c08001021ddc1139bcc02100006,
                0xf43040012a9e92f8005589a7808300037737a41e8942dc42]))
              (.leaf 9145 (packHex 0 [
                0x1541ef,
                0x334ee91356929a60150003fa028100036ec404f12190faee])))))
        (.node
          (.node
            (.node
              (.leaf 9146 0x100033ac2db635123af2c)
              (.leaf 9147 (packHex 0 [
                0x6000000000003077c57c5d2716b36,
                0xc231f9062b037c032dde8e080374d9ce8033f3da8f000029,
                0xac402000b57e9c316e284cb001030006288778c25a0ca6e4])))
            (.node
              (.leaf 9148 0x35528a88d62cfbcb2)
              (.leaf 9149 (packHex 0 [
                0x60,
                0xd849d3ee716561d4a8000a0c20500083f2ee453b8109b30]))))
          (.node
            (.node
              (.leaf 9150 (packHex 0 [
                0x20,
                0x14a40fded9613c013a0000cb620100061c1dc924c6dc5752]))
              (.leaf 9151 0x149a2bf8761601d9f4))
            (.node
              (.leaf 9152 (packHex 0 [
                0x1c000000000001fac803fd4bb96f172d68a80c4,
                0xa85b70491531c3000000000000000d98feaeae7c4ed85f0e,
                0xdd819a008cb31828ac687bb75cecc5b81c700730010ee142,
                0x10a6b314c00bd29803000104861000f517edc64d90ada5,
                0xc820800381b90e785dc9d8e2c08700053eb02ec694e06e6e]))
              (.leaf 9153 (packHex 0 [
                0x21,
                0xd537ff51aae780e29ac000f582010002cad9fb7553bc30a2])))))))

/-- Kernel-checked Algorithm 1 certificate for `9090 ≤ b ≤ 9153`. -/
theorem certChunk_142_ok : ∃ node : CertNode, verifyNode node 9090 9153 = true :=
  ⟨certChunk_142, by decide⟩

private def certChunk_143 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9154 (packHex 0 [
                0x16fb47,
                0xf21ef11c5e1d5160172004a802810005b72838a5cf4aa0fe]))
              (.leaf 9155 (packHex 0 [
                0x6000000000002320ed7ac11067201,
                0xd61d25e29c35602f4dd0e0813fe85fb890ad0bc35780027,
                0xb44020004710fa97886c87a641030003f76b5de5901758da])))
            (.node
              (.leaf 9156 (packHex 0 [
                0x300000000000098fd3ca792908f007465,
                0x429b19a23bc2678e4804015596b0fa87e462166c01940036,
                0xec50200075c58013d4d9603c81030002efd7d738364dcdaa]))
              (.leaf 9157 0x10011fecdfecfec1c6328)))
          (.node
            (.node
              (.leaf 9158 (packHex 0 [
                0x200000,
                0x161f9d44fca6485190c2be9a0b20230f84108b88020,
                0x162a17e89fc3a30bc40002aa18200036248ac68b1b4427c]))
              (.leaf 9159 (packHex 0 [
                0x20,
                0x7bc9f85b9198398a400046620100074f82f91e556f94a0])))
            (.node
              (.leaf 9160 (packHex 0 [
                0x20000000000000021f084f,
                0x407447ba1c5987b025400a50c30200043d92b7d8a5225206]))
              (.leaf 9161 0x7d1c8fb93df4c01ce))))
        (.node
          (.node
            (.node
              (.leaf 9162 (packHex 0 [
                0x1000000000000002c4c5b5,
                0x26762469544ffb031a010a403010025c8aa8f6d2dd179da]))
              (.leaf 9163 (packHex 0 [
                0x1143c5,
                0xefd72117e18c070010a002b0a281000276df1749b38558a6])))
            (.node
              (.leaf 9164 0x1000221b4371c2d1e19ac)
              (.leaf 9165 (packHex 0 [
                0x60,
                0x96aa464da7282f4c1c40018462040003677446ff92808b88]))))
          (.node
            (.node
              (.leaf 9166 (packHex 0 [
                0x1bb365,
                0xbaef9534780768a01ec0077dc281000692016e069785949e]))
              (.leaf 9167 (packHex 0 [
                0x1000000000000005435afb,
                0xd3824f25e9bfb30406019b7c301000bbb9243b131a7ce3e])))
            (.node
              (.leaf 9168 (packHex 0 [
                0x1c0000000000461b6f207ce3cb2cf56fc2c21c6,
                0x3888f08f4021c300000000000000de2edd88c1b252087228,
                0x75824400fa7f1829e7467fa2c6e48b46bab0099001b60142,
                0x2133a8e242aaefaeae00017e8810001120faab22ad5347,
                0x8208000cc29503b9dd05355008700031502841ab5684380]))
              (.leaf 9169 0x76c49f0a88deb2d2a)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9170 (packHex 0 [
                0x60000000000002793827418782dd3,
                0xb9a96fda1dc219015d878e08017e5294703ffbc063180017,
                0xb840200103ab61240eb063d780830016070e67d86e13bd16]))
              (.leaf 9171 (packHex 0 [
                0x20,
                0xdd6027a28b22f87f2e80013a420100022613b835aff9d024])))
            (.node
              (.leaf 9172 0x3eebaccfd63f6857e)
              (.leaf 9173 0x400b05e3ad9e19300efca)))
          (.node
            (.node
              (.leaf 9174 (packHex 0 [
                0x100000000000000051700f,
                0xa59847f81faec7b026400acea301000988dc061b5c469104]))
              (.leaf 9175 0x9e6fb9c0322e065dc))
            (.node
              (.leaf 9176 (packHex 0 [
                0x3000000000008f13612b5f59219798b91,
                0x88ab1b226b42bf29080402c7aa7df000184b87a401ac003c,
                0x50200295a6a4e904e87d44c1030002aea60f277cf8d94e]))
              (.leaf 9177 (packHex 0 [
                0x200000,
                0xb5f013ed18927b6210ff3c40f1ca29943185dc8020,
                0x826859b5a1bf65b03c00025218200033652a91e7854f05c])))))
        (.node
          (.node
            (.node
              (.leaf 9178 0x100037cb05d6a18059762)
              (.leaf 9179 0x2b8ab86ea343a0b5e))
            (.node
              (.leaf 9180 (packHex 0 [
                0x400000,
                0x9c7ec3d54537204ae4450890c40cd006f7447040,
                0x177af7b89e9506c9bc0000de18400027c36fbac524474b6]))
              (.leaf 9181 0x30002c3be6e06130cf3d0)))
          (.node
            (.node
              (.leaf 9182 0x21a894be52679de42)
              (.leaf 9183 (packHex 0 [
                0x1000000000000014a30f58,
                0x2020073280a498b0610032d62301000d791de769773bc6e4])))
            (.node
              (.leaf 9184 (packHex 0 [
                0xe00000000006665,
                0xe023ab6d4455a0b9ab9da4ac78e8b8ccd10180000000000,
                0x452b66f0cd25c0a67a33a3dc3683b10234711c28000000,
                0x324f43d3afae14aae31f680e60035df142005792,
                0x979a54fa6b17e7000292080c00084ad16812affc67580001,
                0xf430800f916b1b95da92e2cfc087004a734d4e629dc85974]))
              (.leaf 9185 (packHex 0 [
                0x10000000000000024a2c4b,
                0x61bc3d2ba05f577038001458e3010002f7584063b725bc86])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9186 0x7815b6e90c27c17e3a)
              (.leaf 9187 0x210615155a492b2d0e))
            (.node
              (.leaf 9188 0x100022b57c80a03f1e4ee)
              (.leaf 9189 0x100028cfebcb1ac427a5a)))
          (.node
            (.node
              (.leaf 9190 0x24e7c7e2f3166135a)
              (.leaf 9191 (packHex 0 [
                0x600000000000020cd4755562cffe0,
                0x2805cb161bc1e68128680e0801a7bce7c8fa9b63c0f80015,
                0x4040200084927e1445d7c1e30083000322633a97297b243a])))
            (.node
              (.leaf 9192 (packHex 0 [
                0x180000000000,
                0xfa5f11f9fda2928bbf651dfc46053703ec2e1c28000000,
                0x5a0c314ed3e058455fa6a81330057121820039d0,
                0x9799cf7df0d5b10003c6080c01ef441215da07c86b880002,
                0x9c30600341e0e3bb20e13d6fc08600035cb82282deb7ab70]))
              (.leaf 9193 0x333802464e5262a82))))
        (.node
          (.node
            (.node
              (.leaf 9194 0x348292bd5b0542c3a)
              (.leaf 9195 (packHex 0 [
                0x20,
                0x26bdf8b1335c34b8e54000e48201011ec3fbd0f97f6b9d46])))
            (.node
              (.leaf 9196 (packHex 0 [
                0x2e6fff,
                0x2cc1fdebb481ee601b40062a62820003a9fe54d19ab01386]))
              (.leaf 9197 (packHex 0 [
                0x8000000000000011c5ff1113702d0b3c608fe086c0378,
                0x6040102ee182882ce65ba24105000f417db321f4684608]))))
          (.node
            (.node
              (.leaf 9198 (packHex 0 [
                0x600000000000239d9744a72f7cc16,
                0x1354fdfe2cc3af037d170e0806e70e8ea396e0ecff30002c,
                0x54402000665f27bbde47a18f41030003b1d556c8f7d386d2]))
              (.leaf 9199 0x4654f8d896aa13988))
            (.node
              (.leaf 9200 (packHex 0 [
                0xc000000000010c5,
                0x373d92521568bbcf02b46231843e846a858e140000000000,
                0x2291537464a3260203389340e700559e8c100a98e8668,
                0xb0fbd98c7a803100067c0a0c017bba1ed06f157509e00003,
                0xec30600035bcf9fa8607d9dd4106000421f25d803e886266]))
              (.leaf 9201 0x53c7c8203d5be86b4)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9202 0x66fb5ce4ccec8e272)
              (.leaf 9203 (packHex 0 [
                0x800000000005487c18e5d127,
                0xf424cc479f938e0142817840e401000361d0fc78935706b6])))
            (.node
              (.leaf 9204 (packHex 0 [
                0xc00000000002fee,
                0x34fdb5a50b9a85cb63e41a3f45fe87da8b90140000000000,
                0xb43e7d97d74a5d95dfa6fbc134008a558c10a4ff94911,
                0xb61a811471803d8009848a0c0057203eb8f9f41535980005,
                0x3c3060004cecf3789615cda4010600053ec9fd4793fd2520]))
              (.leaf 9205 (packHex 0 [
                0x20,
                0xbd71b877e0840ce034000ca22010002ea6a5b2363d8cb4e]))))
          (.node
            (.node
              (.leaf 9206 0xa8b609e584c24f46a)
              (.leaf 9207 (packHex 0 [
                0xc000000000000006b32aa110f1,
                0xabef93deedc0b28037e08c0800a3d4f6bcf0ee0073100006,
                0xfc3040000b92cb75a641950dc083000556ef1c857cbae4e2])))
            (.node
              (.leaf 9208 (packHex 0 [
                0xa0000000000000,
                0xad3196bf29a63958d8eb7fe1ac1ce010ffc0e119d30f98ee,
                0xd6c42b22d880558010588a0c00017054b06bb91844280007,
                0xdc306007f67b8ae4992c59738105000bc5bc7e26e83a501c]))
              (.leaf 9209 0x265ccc85f30a309fa))))
        (.node
          (.node
            (.node
              (.leaf 9210 (packHex 0 [
                0xa000000000008bd3c77169d82a9cf5,
                0xc2926aa21026801b7610e1000000000000000096aaac5be9,
                0xe5e812a087c06b8017fd8a0c00e974481410d1795bb0000a,
                0x7840600c93c68f11cfbe449601050003315ab8a00e310bd4]))
              (.leaf 9211 0x20257b72718809b9c))
            (.node
              (.leaf 9212 (packHex 0 [
                0x1400000000000377c45bdabb97b241a,
                0xea74b562c039c835fbf8e20000000000000002244ce4a588,
                0xc824d8879bc0948029330c1801780961a5a5dc178d78000f,
                0xb840c0094df25a41e1454267410b0148b0b2e22be582d01c]))
              (.leaf 9213 (packHex 0 [
                0xa000000000007d499d3bf85beb7b1a,
                0x12164b23644d085733e901000000000000000c0b33cb7558,
                0x984833e1c140bb803c770c0c033913a30fae411aad380014,
                0xf4404000679dc87e9aff8a7cc1050016c7c10e80e5b956f8]))))
          (.node
            (.node
              (.leaf 9214 (packHex 0 [
                0x140000,
                0x9e9668ac710b9885dc5d42556c910e72156d432020,
                0x16fbe70a5008979709895c820600cfa9181,
                0x80bc67b8ac831d73640f0003ee08080080e228978aad3403,
                0x70204005b76b15a22e12a57840850004d7356a8669512e22]))
              (.leaf 9215 (packHex 0 [
                0x2400000000008cf600192b96,
                0xd67cedf33611f4700a180bcae72040000000000000306bca,
                0x59ecc84f56ace2c12869070e04169a387000000000000000,
                0xc447552cadbc4f6a99d0b027600b56a3060cd117136da8d5,
                0x7b1d200dc001f72285002a7cc8b781ea255ec60002b9102,
                0x8012a7f5b306ad9cd56500003c06140064363f8a96118dea,
                0xa820a00081b558c3ccae605a80890009752e8e059868d612])))
            (.node
              (.leaf 9216 0)
              (.leaf 9217 (packHex 0 [
                0x100000000000004,
                0x905e7fecb7aa2b75893a521a41c38105ad8e19419b44f84,
                0xc25691ac2b00370007dc8a1400a55d48a1b8661ba9780001,
                0xe030a000e2cda49dea82303e40890031858d9515815607e4])))))))

/-- Kernel-checked Algorithm 1 certificate for `9154 ≤ b ≤ 9217`. -/
theorem certChunk_143_ok : ∃ node : CertNode, verifyNode node 9154 9217 = true :=
  ⟨certChunk_143, by decide⟩

private def certChunk_144 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9218 (packHex 0 [
                0xa0000000000b08bdb682f68749b166,
                0x8215864887398ab76d10100000000000000098295fe3772,
                0xdae34849f8c1030067da0c0c0743f35c0a4e29208068001f,
                0x704040050b3beae088423ae6410500072c1d64604b7b6dc2]))
              (.leaf 9219 (packHex 0 [
                0xa000000000011d1669e7cf9eea1646,
                0x539bd1a3644d10573d9901000000000000000b4918cd0505,
                0x7ac7b3c3dcc0bb803c7c0c0c020d15f75502b37400300014,
                0xf440600198f4d73ce8953b3b410500097c15c49855b0ba96])))
            (.node
              (.leaf 9220 (packHex 0 [
                0x140000000000047c3b86d337818d489,
                0x84b8ece2c039c83603f8e2000000000000000371aca85b80,
                0xfb77c0b0afc0948029378c1801bda497edd4dfbd3b10000f,
                0xb840c00187f097234ff073e4410a0002a551d78aa1ce7cf6]))
              (.leaf 9221 0x10006054d3f9992150da8)))
          (.node
            (.node
              (.leaf 9222 (packHex 0 [
                0xa00000000000082d5b5be22e776d50,
                0x2b2fdfe21026881b7c28e1000000000000000059e4b5e554,
                0x4a08a933f3406b8018018a0c0018d05b6b3a9a14f870000a,
                0x7c4060009e05a321fb9bb47fc10500067ee326e69e60c852]))
              (.leaf 9223 0x403f375e1157caef0))
            (.node
              (.leaf 9224 (packHex 0 [
                0xa0000000000000,
                0x4d11accfb3dcb57942ca7d61ac1ce81104c8e11edab56864,
                0xc71c3e3482805580105c0a0c005ab47dbb43722f13180007,
                0xdc3060025b1903d0fa5d4e16c10500027ca8b03543ae1ece]))
              (.leaf 9225 (packHex 0 [
                0x46f0e939477a649482f14026c006f,
                0xdc5020008aa50359ee602bec8102000786826cec8af882bc])))))
        (.node
          (.node
            (.node
              (.leaf 9226 0x461874604cc12614e)
              (.leaf 9227 0x8b3c36c484432ed66))
            (.node
              (.leaf 9228 (packHex 0 [
                0xc0000000000240b,
                0xf11f016f8b589f9638d27e3f860087dee990140000000000,
                0x22af183d9e50c003301b934134008a930c106c377f086,
                0x7a36b4673b803d8009878a0c002d2d9ce0ab0bcd07580005,
                0x3c306000ad2ebfd5ba56330741060024aaed6ab19d28cb66]))
              (.leaf 9229 (packHex 0 [
                0x30000000000000008aa9c3,
                0x57778396a3a2973024a00a100304000d9f98bd956441233a]))))
          (.node
            (.node
              (.leaf 9230 (packHex 0 [
                0x200000,
                0xa042415e893a1689601e6810e40fc409d9747020,
                0x9212b7a4a88b8812c00010818200036c5ca290e96af76e]))
              (.leaf 9231 (packHex 0 [
                0x20,
                0x2fc1b4a898cc5c7680000ae220100f3ddaefbecf78c79a0])))
            (.node
              (.leaf 9232 (packHex 0 [
                0xc000000000004a5,
                0x858d5728152afe3c28494e318440846dcc0e140000000000,
                0x9b3dd1e06f4e89dd273d540e70055d18c101dcb51b66,
                0xc3951c082a003100067e8a0c02e9eba0605c6da950780003,
                0xec306005787c3eba69ed782b4106000a563dd50704016fdc]))
              (.leaf 9233 0x2c22fed4987fa7c22)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9234 (packHex 0 [
                0x200000,
                0x17716323153deb420595ebd3d1661d881c00047020,
                0x1d95185d3dbb54ea1c0001be1820003c6a761a6ec9dd59a]))
              (.leaf 9235 (packHex 0 [
                0x53496db99dd04e88c4988031400a6,
                0xd45020000bd94e66f4a84604c10200076ef7ef5eb6297fb4])))
            (.node
              (.leaf 9236 0x100095e540c22b757a28e)
              (.leaf 9237 0x2000353b8ee63a7f72982)))
          (.node
            (.node
              (.leaf 9238 0x5a124b0379f87cb68)
              (.leaf 9239 0x310236627ad1d241c))
            (.node
              (.leaf 9240 (packHex 0 [
                0x180000000000,
                0xb82ab1ed0996648b71fd1a3446053a03f08c1c28000000,
                0xb7b6841d02ef0dbf8ba5d813400575f18200b710,
                0xfab97af3bec5980003c8880c00bfed335a9381c8deb00002,
                0x9c30800a797972e5a8e11ebf80860002162e0c2857568ad6]))
              (.leaf 9241 0xe613ffd914b668d88))))
        (.node
          (.node
            (.node
              (.leaf 9242 0x10003534561be87ccc1b6)
              (.leaf 9243 (packHex 0 [
                0x400000000000000637bdb6be8935f9dce9136075802c1,
                0xe06020026d0813fcdb922b85c102000448d80453b7e8f0f2])))
            (.node
              (.leaf 9244 0x71286e74b88d8ba32)
              (.leaf 9245 0x20008ba306ea5fa846b26)))
          (.node
            (.node
              (.leaf 9246 (packHex 0 [
                0x1036bd,
                0x9b3dd57fe72fcd400c20019962810006a65ddfdaf8c4ec5e]))
              (.leaf 9247 0x38d447987deee5486))
            (.node
              (.leaf 9248 (packHex 0 [
                0xe0000000000a472,
                0x9146f72023db70182a5b8a4b07968ba16810180000000000,
                0x256d24098079116bbeaa582c3683b40237b71c28000000,
                0x5ba23fa27de3112d3f1c680e700361f142004afd,
                0x867ecf8588d2d500029408100089a2858aee5ea436280001,
                0xf4308001dc02c5ca9c1e091680870004809916b5a968b67e]))
              (.leaf 9249 0x3539d1760d6270776))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9250 0x10002d99ee777049460f4)
              (.leaf 9251 (packHex 0 [
                0x8000000000006224d67d9405,
                0xb6481cd3418d89e0c700a86323810032ad1d5601db9de196])))
            (.node
              (.leaf 9252 (packHex 0 [
                0x6000000000000080a9395dbba2bdf,
                0xa1423b4618c19b80e05d0e080130299fa9c00dd3d8380011,
                0xa4404001476504d2e38da2908083000b4462e5ca0acd0860]))
              (.leaf 9253 (packHex 0 [
                0x20,
                0x1358b06e43192fac724000d522010002de4b7070d4f442b0]))))
          (.node
            (.node
              (.leaf 9254 0x72e992ac133598628)
              (.leaf 9255 (packHex 0 [
                0x102b8b,
                0x2a278aacb095c00c8001b00281000e1e5a6fb49aaa52a6])))
            (.node
              (.leaf 9256 0x10003e53e46942d47c832)
              (.leaf 9257 0x311f6a700c43bbac4))))
        (.node
          (.node
            (.node
              (.leaf 9258 (packHex 0 [
                0x8000000000018918573ecd99,
                0x53f7f71df7168970b9e09641c38100081906795d6b084dce]))
              (.leaf 9259 0x468dbb3c8ccfa6e5c))
            (.node
              (.leaf 9260 (packHex 0 [
                0x200000000000000287a6a3,
                0xedc27a69bca95e503a8015df8302000531ee17a765ae2634]))
              (.leaf 9261 (packHex 0 [
                0x151a71,
                0xa1b6e2bbd8df0300120003168281000396da6da67d5dd822]))))
          (.node
            (.node
              (.leaf 9262 0x545fb4886f93521e6)
              (.leaf 9263 (packHex 0 [
                0x116933,
                0xff9e27525f8bf9c0106002a022810007aad8f80a03b9153c])))
            (.node
              (.leaf 9264 (packHex 0 [
                0x1c00000,
                0x113413c14aca2344fac0cc6c1c64089c090c021c300,
                0xb35fae066b39e71597beef824700fcae1828,
                0xe4e879fd43f4c28d4f9d809a001b91142,
                0x1532e3a2b8d2a902db000180881000207d0bfc9e902c95,
                0x208000a13768ab88182b2a40870003be61ef61cc72ab36]))
              (.leaf 9265 0x10006c49e668684d2bfdc)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9266 (packHex 0 [
                0xc00000000000000266dd5701bf,
                0xb2d7e6bfaac0a90032f30c08005be27f08f8b19ce6f80006,
                0x90304001a551618a61a6144fc0830009bddabfa96a1f95aa]))
              (.leaf 9267 (packHex 0 [
                0x10000000000000001365c5,
                0x139b9577cd129c701e00073462810028cea36d48a506c256])))
            (.node
              (.leaf 9268 0x912e5f9a673b0120a)
              (.leaf 9269 (packHex 0 [
                0x52499cbf89c87614ea304036800c4,
                0xcc5020005cee57b1f8a2e0b881020003d95bd3184f09b948]))))
          (.node
            (.node
              (.leaf 9270 (packHex 0 [
                0x20,
                0xe6f899eb57028fd83c000a4e2010006198db11d028e83b0]))
              (.leaf 9271 (packHex 0 [
                0x80000000000002a3875d79d0,
                0x39e46e6eab2186706dc03e8043810012e5d37ac7b5cac1ae])))
            (.node
              (.leaf 9272 (packHex 0 [
                0x30000000000023542d675e7fb0f2788c8,
                0x2d5d188217422787870414e94f9114258ddeb7f801840033,
                0x5020009e7f7b1c4feaccd301030004569c70b503dc14b6]))
              (.leaf 9273 (packHex 0 [
                0x80000000000007abcb94c43e,
                0xd9c78df9a84388d0a8a07fbde38100081a25f54b63158ffc])))))
        (.node
          (.node
            (.node
              (.leaf 9274 0x427e18a63fd674240)
              (.leaf 9275 (packHex 0 [
                0x30000000000128facf85fe6a3324630ed,
                0x69cb22835fc4c831c80436e00b31434969f1c0b402140056,
                0xc8502000b1ee2c5fd120ef6e810300046e2a5060314d8092])))
            (.node
              (.leaf 9276 0x1000475e29081ef05e1cc)
              (.leaf 9277 0xad63855c69207a3e2)))
          (.node
            (.node
              (.leaf 9278 (packHex 0 [
                0x200000,
                0x1e461a0ff136b5867892aa66d1b026482b265c8020,
                0x12a0379410cf18d18800022a18200049af4523af7c5cbbc]))
              (.leaf 9279 0x4a7657b3e5c37ea42))
            (.node
              (.leaf 9280 (packHex 0 [
                0x1c00000000000088093722388584b313c7b2cc4,
                0xb05c304a1ad1c3000000000000001f2ff9720d6b46e6d8cc,
                0x7b819d008e561828e4991b504d01232075c0073001116142,
                0x6601e00fa5d9a74d900010686100019f300b86a33ecdb,
                0xd8208001ec0f950681a20d06c087001cb5046976482ca990]))
              (.leaf 9281 0x1000528fee884003d3ec4))))))

/-- Kernel-checked Algorithm 1 certificate for `9218 ≤ b ≤ 9281`. -/
theorem certChunk_144_ok : ∃ node : CertNode, verifyNode node 9218 9281 = true :=
  ⟨certChunk_144, by decide⟩

private def certChunk_145 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9282 (packHex 0 [
                0x20,
                0x48132a6a660f7334462733822100e1f9181,
                0x8071b171f554030ac47100042f8808008b1ee900d8d1ca0a,
                0x5820400148265647abc5582c80840003d34cad702f76e7b6]))
              (.leaf 9283 0x33b72ece257d877a2))
            (.node
              (.leaf 9284 (packHex 0 [
                0x8000000000045be817cf8121,
                0x6ff4bc59b2a88fd17f41f5cfc401000b576ec131cb927b66]))
              (.leaf 9285 (packHex 0 [
                0x476f780eba0c204f57c6402a80081,
                0x88502000ea25ec948a750444010200034de179fc85009148]))))
          (.node
            (.node
              (.leaf 9286 0x27270ee13afe3262e)
              (.leaf 9287 (packHex 0 [
                0x20,
                0x225391a1ff41b09d7f4000da82010002362599fa4c878baa])))
            (.node
              (.leaf 9288 (packHex 0 [
                0x400000000000000236edd8ced2b0dd539de3e059c01c2,
                0x2c6020012e4047af61cb51b4410200049e357f81eeb4c1ea]))
              (.leaf 9289 (packHex 0 [
                0x20,
                0x65abaf552cde4c53400031c1810003c4133da8ea7b424a])))))
        (.node
          (.node
            (.node
              (.leaf 9290 (packHex 0 [
                0x6000000000006cca2c8fb83f746df74dc,
                0x632f1aa259029cccc80816ce2e970846a38b90ec01a4003a,
                0x50600d3d89dc92eb91272ec10600033f4b8f6d65094884]))
              (.leaf 9291 (packHex 0 [
                0x400000000000000021d5946cbc41c02d9ba7a04280112,
                0x905020001de0200f94052174c1020004eaa599b3d8ce11de])))
            (.node
              (.leaf 9292 (packHex 0 [
                0x20,
                0x4039fdbdd8c2f12c9c000368181000534be9e521deea364]))
              (.leaf 9293 (packHex 0 [
                0x18000000000000080b126ee2ffe,
                0x40df1a8ede417d80c5ec0c1000ad01e12604143b2c600010,
                0x384080037f4e6b0f82bf182340870003e2a0e4dcf9c47260]))))
          (.node
            (.node
              (.leaf 9294 (packHex 0 [
                0x54125f845172cd42cbb2c02700070,
                0x7c5020017a7045dda6877f2b410200060ea06d3704fb8d6c]))
              (.leaf 9295 (packHex 0 [
                0x10e4ac,
                0xb5fe3d50a01af0600c8001afc2810002b1881f08ada95eb2])))
            (.node
              (.leaf 9296 (packHex 0 [
                0x20,
                0x11b08373f2bd8bae6c0005ba20100042bb9a5c8464eed5a]))
              (.leaf 9297 0x248c64daf6bafdf72)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9298 0x100024f510a45ca1982f6)
              (.leaf 9299 (packHex 0 [
                0x80000000000009d628956c0d,
                0xb713fb316da087f09220649383810003885f15b0d729ff02])))
            (.node
              (.leaf 9300 (packHex 0 [
                0x20,
                0x153a6b01fa5b93fbf2e294e8286012bce181,
                0x82e05b7b9aa7db4dc50c00052c8808001336a6398f09b49c,
                0x582040005a173637d2f4623c408400039a1d80c93db3fbe4]))
              (.leaf 9301 (packHex 0 [
                0x30000000000053647054573c8af915351,
                0x958b1cc29ec3236b480401bfda3d8ae669f9044c01c40041,
                0x8850200013e68627aed1451f810300040cee8329247f5a16]))))
          (.node
            (.node
              (.leaf 9302 (packHex 0 [
                0x80000000000002b9dac656e3,
                0x67bea9550bac86f078c0493823810004ae6148a027fbc8b2]))
              (.leaf 9303 (packHex 0 [
                0x55320a428f48fabf799a4033000af,
                0x70502000cc2614ae388cf7324102001ceefc4892f773717a])))
            (.node
              (.leaf 9304 0x82e939e59f0ea6bc6)
              (.leaf 9305 (packHex 0 [
                0x400000,
                0xa20f3fbcdc81fcdd262146f0c80d0407268c7040,
                0xcdc5e7cf3727a7b000000e218400021c8f9135e3c0b7ac])))))
        (.node
          (.node
            (.node
              (.leaf 9306 (packHex 0 [
                0x200000,
                0xc556744d868eb5c95f42d50c20c8406b2087020,
                0x43605a3e2e01eddc0000da1820008bfca2d93561399f2]))
              (.leaf 9307 0x53201c1e64a4a0a72))
            (.node
              (.leaf 9308 (packHex 0 [
                0x4dd53d32079c072425fac02800075,
                0x6c50200036c2ffe21292af4b010200038929bb0cf19495fa]))
              (.leaf 9309 0x20009683751d03386cf44)))
          (.node
            (.node
              (.leaf 9310 (packHex 0 [
                0x1a3edd,
                0x36302481bc3903e019a00589a2810002baa593959d728bea]))
              (.leaf 9311 0x299c1d1d837590a108a))
            (.node
              (.leaf 9312 (packHex 0 [
                0x20000000000015e1f720b25ff34ccdd2cba63c7,
                0x58ac60d236b2038000000000000749de7c6f63aede15e296,
                0xba864068c039be0386000000000000000911b36562ec6df4,
                0x66b10301fc007ee2285025991e9b3d46ce97df20008b6102,
                0x109be326a6fa3fc5740000990610012c9226e1dbf46501,
                0xd8208001ec4a77fc304944d80088000a547723fb313eb3a2]))
              (.leaf 9313 0x24d0bea2514905b72))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9314 (packHex 0 [
                0x20,
                0x3965a6ca5e0d7c8c140004ba2010003aecef371f1060c4e]))
              (.leaf 9315 (packHex 0 [
                0x200000,
                0x2903c350cc654c08ba092131b184210821bda87020,
                0x5e6413c299684dfac0001ea1820003a2e50172eeda9c3a])))
            (.node
              (.leaf 9316 (packHex 0 [
                0x1f508d,
                0xf10ccb089525ae601d2006dbe2810003c30c6d4431013aa6]))
              (.leaf 9317 0x200033ae0b81de57e6d02)))
          (.node
            (.node
              (.leaf 9318 0x1ecd4146e72d46cdf0)
              (.leaf 9319 0x2599df0abeaac3de8))
            (.node
              (.leaf 9320 (packHex 0 [
                0x8000000000000008a440e2e875e3e7d0fb4b606340214,
                0xa860400182b037e4ed6e3dd641050003353b804d3a61a3ec]))
              (.leaf 9321 (packHex 0 [
                0x60000000000002196f8676563c5c4,
                0xee63067e1cc1fd81401e0e0801f6473a22daf47454580016,
                0x584020016be30353479e1feb00830002102d8e0404ae51fc])))))
        (.node
          (.node
            (.node
              (.leaf 9322 (packHex 0 [
                0x80000000000006,
                0x2b24378b7b2c784f5dfb75a1b01d00112300e0c42bb88a29,
                0xfa4f66a5fe80380008238a08006e10c3ab6e0c0330380001,
                0xec3040008268de7dab1bf645c0840002b79cf35f9cf3a06e]))
              (.leaf 9323 (packHex 0 [
                0x6000000000000291745565f6bf768,
                0x918c862e1cc1ff01417f0e0800b2aad82ab6f7c868200016,
                0x68402001676de2307986bf0fc08300021478b27ae62ae858])))
            (.node
              (.leaf 9324 (packHex 0 [
                0x60000000000002955e97c19c22545,
                0x15639f661e42238168af0e08031365f7bb7b20eacca80018,
                0x34402000419c4bb194b082d740830002d6e5ba78e9355ff4]))
              (.leaf 9325 (packHex 0 [
                0x80000000000000013e0347f41bcbbc6aa361e050c017a,
                0x74606000fb424772eedaaae101050089372a479132f9ba18]))))
          (.node
            (.node
              (.leaf 9326 (packHex 0 [
                0xc0000000000000995425f6eaf1,
                0x587a6bfad8c17a00c2898c0800e37a4d0aa5b50aee380010,
                0x8404002816ff77d74ba0cb680830003efd03b9ba205f5e6]))
              (.leaf 9327 (packHex 0 [
                0x20,
                0x60daf1f8de468e5f8a40013a620100024deb0eb900dd15f6])))
            (.node
              (.leaf 9328 (packHex 0 [
                0x300000000004b8df38c83a680dc557193,
                0x64c328a43e8702350804492bb51d96cee0e4810c026c006f,
                0xf45020013240783fda53fc9f81030169d62df9028a5d6f94]))
              (.leaf 9329 0x31310420c0d52403e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9330 (packHex 0 [
                0x4000000000000001a80b76571b70dd243dc960418010a,
                0x545020005c4794a697eae46b4102000253d9655a0697134e]))
              (.leaf 9331 (packHex 0 [
                0x80000000000029,
                0x82d541d3bd6680942109eae2502d4023f2b8e0d1ae87e9ca,
                0xab5fa2be08004e800e2f8a080013fd9bd8a28c7bc6a80002,
                0xcc30400231d3703a45af51970084000396edcbc29d626f14])))
            (.node
              (.leaf 9332 0x100064d1202d18d3a9e8e)
              (.leaf 9333 0x2001a52b5700528049b7a)))
          (.node
            (.node
              (.leaf 9334 0x213f8be289cc20ae2)
              (.leaf 9335 (packHex 0 [
                0x8000000000006becf0c3e147,
                0xb1da72b5bd1c8ba0f9a0f5900381000352933153f28ee624])))
            (.node
              (.leaf 9336 (packHex 0 [
                0x200000,
                0x228156e342005e6c2d6b47c30f010ec0b12907020,
                0x6e44891767445ef594000118182000f53ede57d107fd43a]))
              (.leaf 9337 0x23aba76388b25e15c))))
        (.node
          (.node
            (.node
              (.leaf 9338 (packHex 0 [
                0xa0000000000006,
                0x6f51a5cfcef5ccf0b03824e1f8245018e378e11e530d4bd7,
                0x652e87c58e806680162a8a0c0044680590393dc93c100009,
                0xdc406000b19ead4a0d5d46efc105000259f11d2ba0145e68]))
              (.leaf 9339 (packHex 0 [
                0x12b605,
                0x744136fdc8fe152011a002fe22810006520bcbff984ee5fa])))
            (.node
              (.leaf 9340 (packHex 0 [
                0x8000000000000001066e734b9e50b7e9a524604500123,
                0x1050600260ac96f7ba56831a81050002e49d0f066fb87822]))
              (.leaf 9341 (packHex 0 [
                0x100000000000129da29aa480d,
                0x9eedc2caf8ab8be0ffc0ffa963820005b675c93a5d79a45a]))))
          (.node
            (.node
              (.leaf 9342 0x3753ab18b811a0306)
              (.leaf 9343 0x21a8075fccc56520a))
            (.node
              (.leaf 9344 (packHex 0 [
                0x100000000000029,
                0x456bc8b5fdfc1ab30afba522a43680310040e1b4d8cf6af3,
                0x5283b5dc5c805a0011e50a1000000464afafe0a96c700003,
                0x4430a001cbaf37343c7dfc1dc088000237ad9b88d51cfb76]))
              (.leaf 9345 (packHex 0 [
                0x80000000000013,
                0x13af49824b277f0b9ba6b462542d98246488e0ea78cbf9ca,
                0xf7f5b425a8804e800e510a080010147cfe39a3e5c0e80002,
                0xd0304000df8047dfed0a085fc0840004bceaadb5d1ec6d46])))))))

/-- Kernel-checked Algorithm 1 certificate for `9282 ≤ b ≤ 9345`. -/
theorem certChunk_145_ok : ∃ node : CertNode, verifyNode node 9282 9345 = true :=
  ⟨certChunk_145, by decide⟩

private def certChunk_146 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9346 0x2d7f95191afa5afb2)
              (.leaf 9347 (packHex 0 [
                0x18f3c5,
                0x368697b1bffd1800170004a16281000225c1641cc60afe7a])))
            (.node
              (.leaf 9348 (packHex 0 [
                0x200000,
                0xc2efa6be8b047e9dc365e2b0d20e08081a407020,
                0x959cd848fbde296680000f018200071b4340f46fc25310]))
              (.leaf 9349 0x3df3627dd0635223a)))
          (.node
            (.node
              (.leaf 9350 (packHex 0 [
                0x58bfb372cce46444c57cc039c00d8,
                0x4450200063389a38131f2f65c102002e8b46e2946d2ef652]))
              (.leaf 9351 0x2918e790b908dc90a))
            (.node
              (.leaf 9352 (packHex 0 [
                0x6000000000000180586ad10f20c38,
                0x9465507e1b81dd811f830e0801852ae812c6f93d31300014,
                0xcc402000632e4b0439307e2c008300020fced745b27e8906]))
              (.leaf 9353 0x2fedfef01d4135ac2))))
        (.node
          (.node
            (.node
              (.leaf 9354 0x2594cccec9c6b62da)
              (.leaf 9355 0x65977987edc84847a))
            (.node
              (.leaf 9356 0x1936bd433a4122bbce)
              (.leaf 9357 0x200022abd5a65358c262a)))
          (.node
            (.node
              (.leaf 9358 0x56a0165c7cacfad9898)
              (.leaf 9359 (packHex 0 [
                0x30000000000ac0ac9dac4ca09e9d84273,
                0x369529c46907794ac804ab5c00fd08fbab0ea8d4027c0074,
                0xd45020042ebba9f31da63b43810300cde49a508410fd783a])))
            (.node
              (.leaf 9360 (packHex 0 [
                0x80000000000009,
                0xc49570eaef73bccb8934bde2502d3023dd60e0cfa615f16a,
                0x99f02fe967804e000e288a080018924ceda94303eb380002,
                0xc83040009905f88ebfd18c7d80840012a873b8aea1922f4e]))
              (.leaf 9361 0x88a238918d146aad0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9362 (packHex 0 [
                0x60000000000004ba14b38b3985b79,
                0x10eba9d21b41d60117d58e08015f559e0be7f0d2cc400014,
                0x6c402000ef37870e274a0afd0083000e421aad41f31c88d4]))
              (.leaf 9363 (packHex 0 [
                0x200000,
                0xb87d0a7172e00cbf2486009291ea2da439db4c8020,
                0xe1f71cbf168b573ec00028218200043bbe62a15d2e6064])))
            (.node
              (.leaf 9364 0x10005138362f1b60ef56c)
              (.leaf 9365 0x4000388f6f8b7e159a13a)))
          (.node
            (.node
              (.leaf 9366 (packHex 0 [
                0x10e924,
                0x410c1bd209184200f800264e2810004577528f71545e4ca]))
              (.leaf 9367 (packHex 0 [
                0x116a61,
                0x454452c7cbb510c012c0034a028100025fac8dfd83fea752])))
            (.node
              (.leaf 9368 (packHex 0 [
                0x165d32,
                0xa82c73c10e2574a015c0043a0281000311d500d51d11dcd8]))
              (.leaf 9369 0x375ab25ca98fce956))))
        (.node
          (.node
            (.node
              (.leaf 9370 0x100042ceeec00cca2ef3e)
              (.leaf 9371 (packHex 0 [
                0x400000000000000068fe11635f8b4cbd3ca3a03b800e3,
                0xc5020016e172a87e5dbafe881020002c80ceaa2914e3342])))
            (.node
              (.leaf 9372 (packHex 0 [
                0x140000,
                0x218e75d135c50fd2be5155535a4a090ab1b30bf2020,
                0x869a273f83169b22c38410824500fb1d181,
                0x80be9eee15d87f58c3dc000487880800794357d142a21086,
                0x982040005a86e1bd50184e598085001032d73392091da188]))
              (.leaf 9373 0x20002e337fd238b7af2aa)))
          (.node
            (.node
              (.leaf 9374 0x6325517106f2b0ce2)
              (.leaf 9375 0x2e56baeb26a544596))
            (.node
              (.leaf 9376 0x1000382ac873110f5987e)
              (.leaf 9377 0x38c2051adf0d48340))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9378 (packHex 0 [
                0x6000000000000f4635895e1b5bc3c,
                0xac446cba2482c40229f90e0807c4270e0c949d5e38e00020,
                0x3440200361c7f75ec2a6053f40830002017988b7827d52e0]))
              (.leaf 9379 (packHex 0 [
                0xa00000000003ea6a045a1e29897a59,
                0xfffb46642465d88ad8910100000000000000500a8080d4c2,
                0x9f49a7219840ea0057ab8c0c046c4b5c4282a5abedd8001b,
                0xac404001d289eabb834ce2a2810500042487ef4a122ebaa6])))
            (.node
              (.leaf 9380 (packHex 0 [
                0x5a4f6b5a841d6bbf31160031000a5,
                0x305020005281c3377418eee7c10200031204c53376f1f304]))
              (.leaf 9381 0x2001a64e0f16340536670)))
          (.node
            (.node
              (.leaf 9382 (packHex 0 [
                0x8000000000009ffd789c9991,
                0xd0f6e32d110d8c410b0112be6381000c046fc2c57e168a30]))
              (.leaf 9383 (packHex 0 [
                0x20,
                0x6c5e005189cd437cc00052820100231305770474d1075a])))
            (.node
              (.leaf 9384 (packHex 0 [
                0x4000000000000000c1f58222e09a6e033218204d0015d,
                0xc8602000953983f5b7135cf40102000ae635c4c7e57223a6]))
              (.leaf 9385 0x926ba0754116e687c))))
        (.node
          (.node
            (.node
              (.leaf 9386 (packHex 0 [
                0x80000000000000711ac28203,
                0x6785826d033a863067403864e38100021926f73b281fad66]))
              (.leaf 9387 (packHex 0 [
                0x20,
                0x2cde4943508ab9196400095a2010003814853bbc6d24952])))
            (.node
              (.leaf 9388 0xc7122e0eaae1e8ac2)
              (.leaf 9389 (packHex 0 [
                0x21dd55,
                0xbf79206eeb5f38c0116002e52282000284339d8d431576d6]))))
          (.node
            (.node
              (.leaf 9390 (packHex 0 [
                0x20,
                0x158ab6b1364fb1207400060e201000350249a0c0ef7d7da]))
              (.leaf 9391 0x973174ce278caeb94))
            (.node
              (.leaf 9392 (packHex 0 [
                0x20,
                0x2fb42e2787251d4ec880014c22010002c5c07fd49b2e63a8]))
              (.leaf 9393 (packHex 0 [
                0x124893,
                0xcb604ffb6c8e52e014a003dca28100061de152ed05cf8462]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9394 (packHex 0 [
                0xc0000000000000118cfddef48c,
                0x907a93b025c0f800606f0c080084cb67eb9e262de510000a,
                0x84040026b8394ffcc47744f8083000231abacc51d6bf6e2]))
              (.leaf 9395 0x5640f563f1846daa4))
            (.node
              (.leaf 9396 (packHex 0 [
                0x400000000000001e438ad48b0fc6267051eca087c0382,
                0xe0602001283570483a855e99410200077203ba15dea669fa]))
              (.leaf 9397 0x100091a6cfab83870ac2c)))
          (.node
            (.node
              (.leaf 9398 (packHex 0 [
                0x100000000000000332f03b,
                0x419e69d26928579041e01aaa43010002fd956c75c32173ee]))
              (.leaf 9399 (packHex 0 [
                0x20,
                0x42fc883ce0003e977d0000ba22010006639982b38f55b9de])))
            (.node
              (.leaf 9400 (packHex 0 [
                0x20,
                0x2c9894662f82effe94c00167020100097144f14f38beca8e]))
              (.leaf 9401 (packHex 0 [
                0x1000000000000005f84c0d,
                0xeca7b959a3239b7044401c4ea3010006ad84c60388edd74e])))))
        (.node
          (.node
            (.node
              (.leaf 9402 0x2e33b039d09c4c5c4)
              (.leaf 9403 0x39d8dff1f071a75f6))
            (.node
              (.leaf 9404 (packHex 0 [
                0x1000000000001c336c9581e45,
                0xa8ac2b7d4f248bf101c1030e8382000306b9a1be27248ed2]))
              (.leaf 9405 (packHex 0 [
                0x240000000000002a6feb1dec129,
                0x41b30403c4c17900c1ee8c1800e51f8e1dbde5701708000f,
                0xfc40c000d460d13c20ffb393008a0003462a1d89e4ede096]))))
          (.node
            (.node
              (.leaf 9406 0x2988a04290daa901a)
              (.leaf 9407 (packHex 0 [
                0x20,
                0x86c17292d780b6320cf4b3820e00d4be181,
                0x811b845902de2faac66d0003ff88080031e244a311c6fa0b,
                0x58204000d20ed43f1c1d9432c08400029060f4525426cc6a])))
            (.node
              (.leaf 9408 (packHex 0 [
                0x24000000000021b7a8413555,
                0xc817e7cfc05a8c718a440c1f7e2040000000000000414dda,
                0x5dd4567e61b549e5f86b0728043038387000000000000001,
                0x21545b8fca69cefbba173027e00b938306286974f48b749a,
                0x2c901000de001ffe28500b6b71567d5e0c294e00002c3102,
                0x802e321602e69d2a85cc00003d0614003008a7d6a7ca8b31,
                0x8020a001b44b904f2533b022c0890005b14c25680a79fd8a]))
              (.leaf 9409 0))))))

/-- Kernel-checked Algorithm 1 certificate for `9346 ≤ b ≤ 9409`. -/
theorem certChunk_146_ok : ∃ node : CertNode, verifyNode node 9346 9409 = true :=
  ⟨certChunk_146, by decide⟩

end Papers.arxiv_2406_06191
