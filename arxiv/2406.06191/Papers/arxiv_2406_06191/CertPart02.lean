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
# Algorithm 1 Kernel-Checked Certificate Part 02 (`130 ≤ b ≤ 257`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`130 ≤ b ≤ 257`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_002 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 130 (packHex 0 [
                0x50000000000362ee892323d54e493b3b1,
                0xb0f980f03a4c87cd0c2db81c200000000000000a2f683efc,
                0xbe2a90f5b0e6cc0604f04b002126658607e5c5fc406d09ce,
                0xaaf20280168002d1c80a0091e85c1104039dd3a800340001,
                0xe850a002a518a025df1af7b9010a0004ccb5216ee08e55dc]))
              (.leaf 131 (packHex 0 [
                0x100000000000001addce9aaa,
                0x5795f842e3ecdc0786806f003fa4c5830acc5e8d9b1355cb,
                0xab7203201e4004990804006259f8bc7abe1554ac00400002,
                0xa850400248ddea79dfd6e5bfc1040002904aa96e5e9d390a])))
            (.node
              (.leaf 132 (packHex 0 [
                0x180000000000338c02d71,
                0x3d8fbffac7dc9e9760380d0f9176e1e386e68b0000000000,
                0x5064c03924e2f7cc8fc9ecb50242402b9021be11828000,
                0xe451de006ce0f1c4c7ca4ec068530510025acc,
                0x5890000000000000008e762db78dd2a67780b3506004b401,
                0x5084a103fa020b76fecf55fbc04070046000bbd901c01eaf,
                0xa783410e007c01808004100068e1c38068044870e2efcaf6,
                0xef001e0001d4183000cc074866603792278000e000082143,
                0x16f29ab3e62487e58b000012081800600df394e1144f0b,
                0x2820e003465be21c45078733008c00046cf82b3a302a10ca]))
              (.leaf 133 (packHex 0 [
                0x120000000000b52d9faa45a634b1ce433edeae0380d90919,
                0x9222f72a68658521a27a44fb366862603a025000677c80a0,
                0x782cbeaf78545d3a9400004c2090007895b7752b3475732]))))
          (.node
            (.node
              (.leaf 134 (packHex 0 [
                0xc0000000000000292dbcdea4e5d926e0aa4cc0604d04,
                0x8c01f7f65820040795b2975c59a876001800bc000f307040,
                0x16e2c9f95f24e9760400001c18300027fd89619008d3a88]))
              (.leaf 135 (packHex 0 [
                0xe000000000003395dfbba6a8ef0cda12f76620505586,
                0xf10650c6303000000000000006e05ffa80d23b8aa8cf3798,
                0x460406019ab65054842e19128e9cc34093803a0254006854,
                0x8080022b8d430d803d851580300158001a80e10003cc425c,
                0xacdd8cbc5f00060000358a100021c5d215f7d930d1580000,
                0x343080008e26d1dab603f253008700026c002bfa7016c596])))
            (.node
              (.leaf 136 (packHex 0 [
                0x16000000000034e4ba8e2cd3e9a2b5cf65b43603c0,
                0xd9171b60272bc668a000000000000d0b9526a9e7c5181c82,
                0xc1fe30262602ed02605518240000000000000637848d216a,
                0xe3eb36537f4c060520500024e78588000000000000001f9f,
                0xb1645e1576e6d858cd05a0444011e9090e289a319e0625cb,
                0xd88d2406003a8008b1101801a73d3f008d44032320068032,
                0x4371c3000440b8c374a7a93ae30015000106143001115,
                0x68e66309d845100001f881800087e907017316a06c80000,
                0x3c30c003fe39a27189e9620fc08b0005942ec06d2eae6142]))
              (.leaf 137 (packHex 0 [
                0x4b9e2af1d312c3197da5204a034000b6009060,
                0xe2d1911f73fbc5d90000064205002083849def7ccb899e])))))
        (.node
          (.node
            (.node
              (.leaf 138 (packHex 0 [
                0x500,
                0x10db552dec0c0ca391ba4beaec80d03039c54506,
                0x55be9a24000000000000acc778cadd01d1fc21f427ec0807,
                0x9087e0592c0608000000000000006581fcf1a42333906c9d,
                0x6f07e06d8027398a0e0000000000000002d834950cacabdb,
                0xeac76084058001141121805c5f987fe6fb9b488b0088047,
                0x7971c28014c424d1ce1290dbad001c0001ab182800d5c,
                0x6965339e0297ed00002e881802715b664d1d9678f6e00000,
                0x5030c00a6474f7e4e281d2c0010a0004191df511ffaaa7ca]))
              (.leaf 139 (packHex 0 [
                0x800000000000,
                0x7e8699d00339054845bd0cc0604c048001ef80581000fe,
                0xbf79d8d50429f1c001a0000ec28200034cc021b232a913be])))
            (.node
              (.leaf 140 (packHex 0 [
                0x480000,
                0x8effa47ed42087dd0c665f12c0601719a23a82657,
                0x44d20000000000000177d49350cab4519f569a6ae0383283,
                0x4f01d6592c7000000000000001376d708d38214af13d9478,
                0x31027400b45050c0a5605c4597470157c2203001d0004520,
                0x81401262be46a1d3f7d63040300158001a78e2c027db0c6c,
                0x2064a6782480080000510a280189fe6add32da4664a80000,
                0x7c314002632c802c34c529914113000283ed60f04030492c]))
              (.leaf 141 (packHex 0 [
                0x240000,
                0x36dd89b088e8118b963f07a16440781d2543c305bbe,
                0x20e10000000000000faaddf0df8befeec22c53e4e0484685,
                0x4503fd573038000000000000078690c880e3f29969f831f8,
                0x4203b001635250680c0c0673ea830fd95ea03e0294007b9c,
                0x90a026aa061adf2b92b8c4003801c8002b00e10002ba2832,
                0xf8697b578000a0000778a1400526089d68937b23c980000,
                0xa4408001c73f101a791bbd4d4109002311044ccdd9948e36]))))
          (.node
            (.node
              (.leaf 142 (packHex 0 [
                0x8000000000008f60bfdaac99067d942e5a52701a0,
                0x60708a210bdc0f3438000000000000453d1ef72f25e628f2,
                0x38f3680e0c80d1007333cb0c00000000000000334f0a4246,
                0xb535f8aab2ee0b00870022f892140faf2031b09099647d10,
                0x98057000a9d202002254caea940e1a2c87001c00019c182,
                0x6529f78163356873100001f0810005aedbab9adfa82a1,
                0xd820800204131ddc1fa2a4024088000d5b98b3ce9439dcc4]))
              (.leaf 143 (packHex 0 [
                0xf000000000175312b5877b09324d0e9fc7f610200,
                0x789e105a1a55ec3470000000000022f5dff5a55dccdab26d,
                0x87cb281619222a4248a98c1a000000000000968e1053ea59,
                0xecf1a81483fe0443f8496032b3c2c600000000000002e35f,
                0xafa565a09f02f2d71f85104dc0232ce50b00000000000000,
                0x181ea757550b26032dce330660524018674915c8e3239a88,
                0x7bbd0a27040800570010ee1024517b533832985f9290380a,
                0x5c000bbe2040018f44c79f9bcca8ced00d006200082638,
                0x80024aa1f8c486672fdca00320002d2308000e3abbaf816f,
                0x2759e2001a0000fa288005422b70de31239d9e000002b104,
                0x62c8ff41c2cec3513000007862003c431b60186d9edc9,
                0xb0210003a9b657dca3a37914808f0012e04c8f35993fc802])))
            (.node
              (.leaf 144 0)
              (.leaf 145 (packHex 0 [
                0x1c00000000000,
                0x8657d0f5aa44753f12a0b88320586508bc09435b30600000,
                0x170ba51f99e4bb4fc3b0faa85104e402395a50a0,
                0x118b3adc854c980831f0504002bc0088b0,
                0x81000ce71857097020fe5b403401880020d0e2005da8738c,
                0x48a6b70e4e000680003f0a20012d0ae71b8555d839200000,
                0x3c31000486ec24fbc5b7cb8a408f00177a1769eda63f57da]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 146 (packHex 0 [
                0x4000000000007b9b9d,
                0xf48b3c2f1f679bbecfb80d03039052a0620089a1c0000000,
                0x203371bbe9aaefbf375af0240706506a403b3945860,
                0x6ced9288cd15f8607e3df05a0444011e50,
                0x90a051e82e8aca161983a4c05002c0005680e1001b1569e0,
                0x13e2212e5f800e0000d10c10004949acc78e133a34280000,
                0xfc408001d6b971815bf4aa9d010800033133ef738328bbf2]))
              (.leaf 147 (packHex 0 [
                0x240000,
                0x23475b07007401acc90745e0e340781d2623e3c60fb,
                0xf4d100000000000039c4a82e1d19ad6f6886b1ca60484805,
                0x6d043038303800000000000004175daf872bdc59bf28b738,
                0x4303c801727050682145ce0c7512937190e04002a0007ff8,
                0x80a06ee5948f036942e082803c01d0002c30e14013fc1e29,
                0x7c7b54f6a4000a00007a0a10000da4a01d6139263b780000,
                0xa840a00210c56e21c37f7509c1090005356bc20b86dea796])))
            (.node
              (.leaf 148 (packHex 0 [
                0x900,
                0x16b613a0c3f56065b11504be580d02e3504a905,
                0x29419a4000000000000050e70aadb8d133fd23f122140706,
                0x806e003ebb258e000000000000003560fa7b0682f552607f,
                0x1b0660514017d389182df7cbc753f627f5513c06403b8009,
                0xc902802e3e178709f804043a00160001b78c280097dad9d,
                0x52a859d70a80080000538a280045ef5e5470590f29880000,
                0x7c314005a49f0d57e48aa92e811300054aede61f78ea073c]))
              (.leaf 149 (packHex 0 [
                0x600b54,
                0x99724922dfc2620005400065030b0009c62533b69f86e568]))))
          (.node
            (.node
              (.leaf 150 (packHex 0 [
                0x500,
                0xb501946f9ef4a8dd7e7ab7bc380e0323d05ae07,
                0x2dc11a24000000000000ee5fd9d4fb7146f12a1d7e5c0807,
                0xe0914063a7c5880000000000000061c47cd154ffa1848194,
                0xc7082074002b3b4a0e000000000000000bd1cfb55f4c810e,
                0xb57e08805c8012c1121809665635d0e86e83c0d808804a,
                0x8221c28003407fbe37624b98d6001d0001c31828007f8,
                0xb1a380cf5f3edb00003088140008b6f315b218e270300000,
                0x5430a001b61c6c1257a9ba78c10a00055f45acd81b82a012]))
              (.leaf 151 (packHex 0 [
                0x800000000000,
                0x37a3fc382ed0a562bd465590c0a8b90f760f1da46010002c,
                0x4347e776e17b5ea003000028e282000622dded25f1dabeb0])))
            (.node
              (.leaf 152 (packHex 0 [
                0x160000000000951fee9d047bec9fc06c4b4bf603c0,
                0xe92e1e982f253068a000000000000b80ab8d2b6347999dd4,
                0xd912302628c33c02cebb98240000000000000bdf15a00c3b,
                0xd090d09dc16c06858057802acd058800000000000000181f,
                0xf888d4852534f45c8705e04a001464090e907e0dccbbf04c,
                0x1845bc06403e8009b6901801c4c465e469179f35e8068034,
                0x4a01c3000fa97ff23f795ba5b0001600011a1430009af,
                0x5a9d1918f8e9700002188180032d43d4ac0fc2488c80000,
                0x4030c0002b7f398dcd50651bc08b00032c5a339009b00534]))
              (.leaf 153 (packHex 0 [
                0x2800000000000257209a4,
                0xd82f464254b8efa781111414900f51d4c080000000000000,
                0x3a636c5f4e412abfcc4920a407b001e05920c026d94363,
                0xfbddacdcb680170001d68c0c00a1647ee598fd33f5700000,
                0xe440400002220281c2125882c085001f0608deb14e7bf53a])))))
        (.node
          (.node
            (.node
              (.leaf 154 (packHex 0 [
                0x100000000000012374ddff86,
                0x2aa2d95e822b3c0989a0bec09cd7a6039e72f7b65c06d4ce,
                0x225204202d4008fb4904000c54149799e5b3ce5400540004,
                0x1c5040010b14c4c23f033f8c8104000217fb0eb3b59bcfba]))
              (.leaf 155 (packHex 0 [
                0x3800000000000b741c87044ead043e9e85fe78,
                0x1415a1c2c19e238c0c00000000000001877656794be5cdcd,
                0x55351a11c10400687e9415548016089f0b8d649f580e8096,
                0x1a5d202001483f82ce985cbc6ca002b000353182000980,
                0xec09f2d8d98b53000035881000884aaaf8a5b0e2df080000,
                0x343080001a6bdfc0eed326f4c0870003cc254b5bd56d7dcc])))
            (.node
              (.leaf 156 (packHex 0 [
                0x18000000000155b8a4b16,
                0x3aa2d36db678655a603c0e11c1c262909ac68b0000000000,
                0xc1435c9014225998fbeefcf702628833802c9039828000,
                0x1ba19c415efadf14cf0d26fc0685d05e2030644,
                0x58900000000000000248c15e11d0e7e0b387acb06a056001,
                0xa464a1141bac5607e8da8de696007804e800e44101c03cc9,
                0x3e258643598b8080880480007be1c3000787c4ab2906ad85,
                0x35002000021a183802549151c65802ac9ef000f000092143,
                0xdc73cc72fa6cd98df0000138818002bb96eb704e10b77,
                0x2020c000ec32cc9bbeefa602c08c0002cfee937f19d96bbc]))
              (.leaf 157 (packHex 0 [
                0x30000000000000000fc2d7246,
                0x269b6f334aa38220176004c4e4880009f9cecd706a29162a]))))
          (.node
            (.node
              (.leaf 158 (packHex 0 [
                0x1000000000000003e1f7e22f,
                0x66eb6c27ef97d406856054a02887c583013044b871e5d388,
                0x3d4202a018800340880400291043fa173e82761400380002,
                0x145040013c49055cfc1e6c2941040003c8c1ede7dbbcaa84]))
              (.leaf 159 (packHex 0 [
                0x6000000000027d,
                0xe8e553dd16cefd644fc3a7301e074950f1116fbea3428000,
                0x4488cd016e39dd420757c2b80e0c00c7406a530,
                0xb08827d1f6d21f0b912f21c07c052000f5e900c000f0a715,
                0x67d2fab906801100011c0c0c002662f0a40056128fc80000,
                0xa44060013a4c37c1aa22ce880086006b91d12c2a7ff946f8])))
            (.node
              (.leaf 160 (packHex 0 [
                0x300000000,
                0x8c0f100efab92057e5eebdd540a0b10e860d9e1260a0,
                0xd6bd4ca2ed208c9bbbe9c307c06c8026920,
                0xa1019ec6ddb4b6b02434c800580328006d3901c012efa266,
                0x25208124a5800b80009a8a1c00697925cd14a7b633280000,
                0x6c30e000a3b6ca62ff30823e408d000361a571b76b090472]))
              (.leaf 161 (packHex 0 [
                0x10000000000000294261895d,
                0x529bc341db07840786d0762046a845836012693b22c84177,
                0x2e5003401f8004ee08040009f2638d9493bac37c00400002,
                0xc050400194e183be1adaab9dc104000297372c19b575ee1a])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 162 (packHex 0 [
                0x100000000000022b9f2e67c2,
                0xf211b9ba7cb27c090920b1a08b404603203c62a464a81fa3,
                0xf1c404002ac00832c80400148a819f3e54bd0b0800500003,
                0xdc50400025770f429d1e925c01040010203c555674799580]))
              (.leaf 163 (packHex 0 [
                0x200000,
                0x517454218ace5ec9282f1b09008340351b0a020,
                0x21dcc497494545bf840000d620200033a3a496c5a1773e2])))
            (.node
              (.leaf 164 (packHex 0 [
                0x500000000000012691390,
                0x31f315fe648b161381110813380db04cb100000000000000,
                0x8f570eb769cada8b3ef560a0074801b5f12180040ad0fb,
                0x759cb1e45700160001b58c1800394aa1cbf0f2ad16e00000,
                0xd840c003747b9938e9cb62f3408b0002024d67df1a066dae]))
              (.leaf 165 (packHex 0 [
                0x1200000000001c0,
                0xcf158826e1718b7c810527b01c0687d0bbe0f2bc13478000,
                0x10e19f0e2467faabd68774e80d0a60a1c04b228,
                0xb186ff5101e2196e290249806c045800ba09028005f58172,
                0xac4c4ed75d800f0000e60c28002da494e0df5ff9bc580000,
                0x8c314002604515df5f70db4f80920003558cff637d5b8c44]))))
          (.node
            (.node
              (.leaf 166 (packHex 0 [
                0x800000000000,
                0x137f5b9724453c3263ae20d4c0a8b70f380eb8e66010014c,
                0x4c4be39dacc466200300002802820014a88df347f0a9f290]))
              (.leaf 167 (packHex 0 [
                0x80000000000a77cb01c3da5e285e09ea8980b01c0,
                0x6c858ce611bd36343800000000000149954366abe5631a2b,
                0x9d1f58100e8101c0a34e0b0c000000000000001ab7b52ba9,
                0x9dd4e9dd3bfe0c80a1002efb121438f46854358715f96208,
                0xb0064000d8420200264ebe17fadccc12ad001f0001f1182,
                0x8acdf060d78e0a6fac00002388100099d5a4d06f43335b,
                0x982080007b0017cbc866e160c08800042aa814899a5875c0])))
            (.node
              (.leaf 168 (packHex 0 [
                0x7000000000015af2fcbc5008711bf3e6d673a8191d22ab03,
                0x3bec0c1a000000000000dbdebc49fa36a89d4b0243260484,
                0x90590045e6c2c60000000000000351582a3c12b5bc0e96c7,
                0x6f85c05cc02f36c50b0000000000000030cb2fbbdf289477,
                0x6e3217072060c01fe3c9140000000000000007127ae2eedc,
                0x1946d5050209006480158a1224374a81f0a53eae0512500b,
                0x69000e8c204005d70781010498a96e100e006c0009d238,
                0x8008b328dcaedf16567f00038000350308002c48d11c8e92,
                0xc313e8001c00011e288001d7308e596e7edcb16000030103,
                0x800493a6a151f7e57ae70000080620004ff25a3747f8f6da,
                0xf02100022814b81e4dcee673c08e0003f4c44a61c7a43fce]))
              (.leaf 169 0))))
        (.node
          (.node
            (.node
              (.leaf 170 (packHex 0 [
                0x1c00000000005,
                0xc06f514d26ed44a095e7c6c76064750abf0d171c30600000,
                0x467335e094781916908448785c05d602faea50a0,
                0x4518e228381b623b6525b048032800adac,
                0x910015521ee0088fad7386403801b8002788e200147bcf1a,
                0x4f9e813bb880070000480a1c00142737f2f2840980880000,
                0x4031000093bf429bb3b72fdf008e0004f9158c2140bd2a00]))
              (.leaf 171 (packHex 0 [
                0x400000000000ec6ac6,
                0x7655a4d19b30bdedf4180e03643868e891e2e1a1c0000000,
                0x6fc46d9ae834cde76e6b28f408075082c0539ba5860,
                0xda7e0658000bbcbacd95f0660518017f54,
                0x90a1cadbc186dafb6faf9240580328006dd8e1001262dfa6,
                0xdbbc257b5c800f8000fb8c1000e65d9154df6c493aa00001,
                0x20408001cc0f40ba140049a4c1080002f0e7f71cb19f7b66])))
            (.node
              (.leaf 172 (packHex 0 [
                0x400000,
                0x2caca92de81bad0bcd79c906c058801b8909040,
                0x25a790eb8ea8cab2c00009a2050002d0b054757729e210]))
              (.leaf 173 (packHex 0 [
                0x2400000000008e1d0db5161320d3f59f1d03460380d10118,
                0x642051a068c86d4116c0f969dc17f8a03802380060c48140,
                0x3b2829e142942ece64000048192000aa82bf11c7067c4ee]))))
          (.node
            (.node
              (.leaf 174 (packHex 0 [
                0x28000,
                0x15bdfd804c4f2f4542e9f73780e0cc0d8807a034,
                0xb08f9ddf4c789e46ea0468008005780111b900c00a96e515,
                0x9306b39c5080118001330c0c003be8bdfeecf21aad880000,
                0xac40600483afb39e44871b2740850005600cf4f3f686956a]))
              (.leaf 175 (packHex 0 [
                0x2800000000000126351e2,
                0xcf00ef26226ebcb981110412dc0d4464b080000000000000,
                0x60258e776c4d2321c5d4a09c072801aa3920c0072bcb84,
                0xb8f22b778c00158001ab8c0c0024f9d5867b233a47180000,
                0xd44060037eaf081b9269f434408500054132dfd2f511b70e])))
            (.node
              (.leaf 176 (packHex 0 [
                0x800000000009f71f511a2dffd8850361605310200,
                0x78a190d31b9f2f3438000000000000fdf3c4b4b273bb0324,
                0x751581111214500f0540b0c00000000000000a33572d195,
                0x6338d528ed8a0e80c400415814145aed4477263ab5e12da8,
                0xc00760011c42020015ec833efcbc3d7d5d002300026a182,
                0xd7b1f983c0388df1400002a081000591756dee0207513,
                0x50208000549062e4c153e1ef8088000ffb2bb0fc14e113a0]))
              (.leaf 177 (packHex 0 [
                0x8000000000038528a2f606bf50127dbded2a603c0e,
                0x11a1bcc282e68683000000000000000c8ed0de3d3f867389,
                0x15990680550019ba09040001489f74797db84c8400800008,
                0x3c604003dbdeab190e2550db41040003e31fff5a70e2c276]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 178 (packHex 0 [
                0x60000000000c77525a12c6550547ab,
                0x5208cb9022080ae92b720fb1c342800000000000074d3465,
                0x91414ce503cbc6c180f0dc0ee408f354b080000000000000,
                0x245f1a95b05dac423aa5e08805e80136e900c004df1fc2,
                0x30f339baf200128001518c0c00261056e708605be1480000,
                0xb4406008029ec2858e87ba91c086003e9e4fb6c00fff4cd2]))
              (.leaf 179 (packHex 0 [
                0x2774348e076ac7a8ea94a04002b80087c48020,
                0x6f4e50e18acc91842800005420200020175b41c469203c2])))
            (.node
              (.leaf 180 (packHex 0 [
                0x4000000000008b29a5,
                0xdec33e02520b3d51d7180e0343f45fb07d1d29a1c0000000,
                0x2dd878557827dc3ae0382ec40786f078804903e5860,
                0x15f838f2f31e2c2678853b06004bc0154e0,
                0x90a0c92b88a0ce9d207e6dc05402f8006378e1000ad62702,
                0x4bbf935b84000f0000e80c10004814631e50c40dd7180001,
                0xc4080027f3433963170d06e0108000fe596d0e80e571f0a]))
              (.leaf 181 (packHex 0 [
                0x18000000000002a204efe643904e,
                0x7e7911a424098a10cba0aed0e6060005a699f937925822d2]))))
          (.node
            (.node
              (.leaf 182 (packHex 0 [
                0x18000000000e617b523a6,
                0xff0cdba5a117312ca0400f141215a366d8068b0000000000,
                0x4b1df5803c8149d13291da33902a2d43c10399b11828000,
                0x38010e76998ebf214580d9cc0706606c203cf80,
                0x5890000000000000008e2ebb02167519a416eff074061402,
                0x438911e099b1c47c8923556ea0080057801112901c056d7,
                0xf12ce5903d0066809004f0009091c3000d674f6bc9e1f96f,
                0x6e00230002641830000a4cdd56e8c9feac700100000a1143,
                0x22302a15d1074d5fd500001508180042bfa0294d22614f,
                0xe820c000bc77721c9d34e1b6408c00143df9117260556da6]))
              (.leaf 183 (packHex 0 [
                0x380000000001d258dd,
                0xb0839801b8f4c7e36081003e53c8dc0f0e251a180000000,
                0x33712e3a7d1962fc488a79a6c0807d08f20613405850,
                0x64092723474962c33875505e04840139c8,
                0x90801db5d9327c2e08077a00440248003f50e0c00021403a,
                0x80bd84842400090000660a0c002ca4864b4f47e00dc80000,
                0x5030600005955f5f8ac836e2c087001b956b2201611ea812])))
            (.node
              (.leaf 184 (packHex 0 [
                0x10000000000003a6b00d077f,
                0x17fb5cf0154b74098a40d080b5e86603bd4e4c22f9e96ee8,
                0x7ff20460300009f6c804004491ec814c39fd93dc00580004,
                0x5c5040012cccc939ecb5f3f3c104000cea878dde1b77b576]))
              (.leaf 185 (packHex 0 [
                0x200000000000002d4c7f3bcc,
                0x34f5189ee0a1c0705e0602032090586137b158148a76146,
                0x1f2202e01ac003c8880a00359bbde14f60d20964003c0002,
                0x4850a0015e262dfb56398ea60109000b1c8d1cb60124f572])))))
        (.node
          (.node
            (.node
              (.leaf 186 (packHex 0 [
                0x40000000000000f9f,
                0x259d71066fb845b0736b0a60a2804b9dca0606f4c1a40b6f,
                0x40640d9805402f0006218e08001edd30b838943dd0e00001,
                0xfc40400066297ff4b5e83992c1040004e58c0ec7dd6ec594]))
              (.leaf 187 (packHex 0 [
                0x280000000000006f2a60d,
                0x5ee01f61c99b50a980f0e20f9009a368b080000000000000,
                0x2ad166213874ce384c6aa08c062001495900c014c06ce7,
                0x845b083b64801300015f8c0c02597a75b6e5b49d72580000,
                0xb8406000aadda1038c10e26240850005f66987694c66612e])))
            (.node
              (.leaf 188 (packHex 0 [
                0x280000000000156a03cfe045,
                0xf9c66018bebe140c0e9155019d12c6080000000000000034,
                0xe91a3480de06b481f16f07e06dc027680a0c0311a96a3acf,
                0x99f81bb80440230003c20e1401367260cd6bb7351e400001,
                0x6c40a0042ffa740e4b45ff6a408a0003ae33659b873dd5be]))
              (.leaf 189 (packHex 0 [
                0x500,
                0x3aaf7dd9c9f479be1b0e6d52be80f03846c6fe8a,
                0x27091a2400000000001254a88ee03e48ccab3aea599c0909,
                0xaec0879cc58800000000000000bc93d9a555d84a096fa7,
                0x3b09408880389b8a0e0000000000000005ab1672bfd6a811,
                0xb88b4e09406a8017a112182e3db5287639cdc1a210098053,
                0x9dd1c28009a71748f9ec04af2a002000020f1828006a9,
                0x2f3052b62ddb42000036881400c8d26aa5105753db100000,
                0x5830a0041b94a80ea2b9f3fe010a002ae0a01208cc8339be]))))
          (.node
            (.node
              (.leaf 190 (packHex 0 [
                0x800000000001b0114346459a348bf4b7f53ba0380d,
                0xfd17da1f24386830000000000000008b022fe4ff719371f,
                0x8e7f06004b8015300904001c934cb8c5107be57400780007,
                0x34604000e2e424b0baabe95dc1040006d7eaa1066e58d552]))
              (.leaf 191 (packHex 0 [
                0x2b055417f9ee9344d7f0205003ac00df7c9020,
                0x1df44631816ab4137800006c20200033f82ecc53628356e])))
            (.node
              (.leaf 192 (packHex 0 [
                0x480000,
                0x28a6a3eea7dcf373e60b784200c0781d2583c985cc3,
                0x14d200000000000014b12be9e3fb050692473314a0484685,
                0x4804018a2c700000000000001080bf5a8503189d29d012b8,
                0x4203ae01625050c7ec0295d8c4ca4d15ba603e0290007a68,
                0x814018fd3949d91474d592c03801c8002a48e2801ef7e5d6,
                0x2e38cbb4ff000a0000748a28009f71a57bbde919c0d80000,
                0xa03140056f6b7c2a8b8aa0b501120002dcb52565b60ae560]))
              (.leaf 193 (packHex 0 [
                0x10c1f6dd6,
                0xff99e841225401900f40025a8403000d0ae1879fd857693a])))))))

/-- Kernel-checked Algorithm 1 certificate for `130 ≤ b ≤ 193`. -/
theorem certChunk_002_ok : ∃ node : CertNode, verifyNode node 130 193 = true :=
  ⟨certChunk_002, by decide⟩

private def certChunk_003 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 194 (packHex 0 [
                0x80000000000dea604245f710f882b17dbeb7f0200,
                0x789c902119bea434380000000000030091d506108a73a0c9,
                0xb345581110a13900e1848b0c000000000000003979cd272a,
                0xd65f91d273560e40bd803dbb9214553aa9179ab452a1ad38,
                0xc00730010e620200179a935f73330fd2990022000250182,
                0xc9f995d5ba3a9663b00002888100031e15463df0ac16c,
                0x48208001e354016f68a9d27ec08800175f1d3d84d210a5f6]))
              (.leaf 195 (packHex 0 [
                0x700000000001ddbb68d2b33e16a38db6e251481b21833c84,
                0x76620c1a000000000001536abc2c6b95a9b9c3fdf55a0505,
                0x306a605e1772c600000000000009000c196b277746593aba,
                0x8786706d403dff850b00000000000000e909677c3a7864a5,
                0xe1f7130800704028da0a1400000000000000079916fb9a7a,
                0x3b0b5038f209c073001aea9224764c46524b719c152f600c,
                0x760011bc2040038028b9a5751fc238c00f0078000bae38,
                0x800cba1523c9aa2164968003e0003d83080252df912ee5a2,
                0x9b70be00200001442870020526ea160aace42b2000035104,
                0x30efa8306a428d73f7000008862001e716379698499ecd,
                0x582100030825e1c3f5616b72008e00020446c848090241f6])))
            (.node
              (.leaf 196 0)
              (.leaf 197 (packHex 0 [
                0x1c0000000002d,
                0x9a032283443abbe8b8033194606c868d0712086630600000,
                0x16bd5b874eef9aaf547a5c786706de03e87050a0,
                0x13144ef63780025a3e08b050039c00d8cc,
                0x91002b2dbc18f2387132bd803c01e8002ef8e1c00755a190,
                0x6abb22f3b500080000510a20006063248a53d5709de80000,
                0x4430e00179cd0898119ed077008e00061658ba44707d706a]))))
          (.node
            (.node
              (.leaf 198 (packHex 0 [
                0x1c0000000,
                0x1232a59dbb36a61e9fcb4c5b40888709e60731565860,
                0x35b3cf1d60d2d90c2608a507205fc01f654,
                0x90a364dddfcfe459460496006003a00089090100052df377,
                0x524bc108d8801180012b0c100056b035b4344a372be80001,
                0x444080032d289a0fc71f04c2c10700029b287d324c89b13a]))
              (.leaf 199 (packHex 0 [
                0x400000000011eaa,
                0x5c8a92f1dc836cd87c274a0401015924e0405b1e6810007b,
                0x38d15f0f8bb4e32004a00052830200c43229ea93b0de3672])))
            (.node
              (.leaf 200 (packHex 0 [
                0x900000000008d365a2f,
                0x2e86da794b63bebbc80f03a4cc7d38c3e6b9a4000000000,
                0x1ac96e28d3f6f19bd5dfa62cc090900ade08672058e00,
                0xca9cc0efb37f8589a2c8e1086078c02e224a,
                0x180000000000000006a657c2e169c30e318f9207c053800f,
                0xd49028078825f97616cb84769801d0002b70c28028102091,
                0xf2bb5bd365800a0000770a2804f857706333571fad880000,
                0xa03120012457ea7859b0417a41120015b275bed5e44f7040]))
              (.leaf 201 (packHex 0 [
                0xc000000000000310381b3995743c3f723f79c0888109,
                0x50067eb05820619376fcb8ef38dd24c02201280020ec7020,
                0x13c9eae7aa02f42f6400002818300031393e4c713cf9bf0])))))
        (.node
          (.node
            (.node
              (.leaf 202 (packHex 0 [
                0x400000,
                0x1a4976a25a52e53d2861b306405040175d89040,
                0x5c357bb5ac083f83800008c205000259ed13e4ca125ff8]))
              (.leaf 203 (packHex 0 [
                0x500,
                0x128da0edda6b5accbc055de3b780f03a4a07758b,
                0x4d0b9a2400000000000160cf605d9a8e2521e65722640909,
                0x60b920952aa58800000000000001bcc12e77b8f49da3d3cb,
                0x5f09808f803d874a0e0000000000000005d6b1aa3f57d921,
                0xe73d8209c06f00196110180ec4ab615f25b11694a8098056,
                0xa771c28005837146c18c42abbe0021000228182800285,
                0xe7c6ae87c51ec5000038881401fb1827b7b85ceaeee00000,
                0x5c30a000c4010c1985228dddc10a0002bc9cbe775e93f7bc])))
            (.node
              (.leaf 204 (packHex 0 [
                0x280000000001721f33094fe3,
                0x646c9d6d5f43dc0c8f616f21d2e6460800000000000000b6,
                0xf8c4c7de857be8c0b17084074402b588a0c0543a946a924,
                0x6c2c85ac0440248004060e1400708c4e7eed947d50580001,
                0x7c40a0010e53df1658ad51c5408a00126181c4c76bf1af6e]))
              (.leaf 205 (packHex 0 [
                0x3000000000003247928baf76a6e4f1b7bea2ec0b,
                0x8d71310156fd6609000000000000000d5aba9159ddcc972e,
                0x77d705603fc00ff6090e0060dd814ad20ee8949c00680005,
                0xf050e003bafc6c1260a3d75fc10c000593a42b5fea7ef280]))))
          (.node
            (.node
              (.leaf 206 (packHex 0 [
                0x1000000000001ff22f722ca3982b762c3dcd440d,
                0x90f1a5c24c7ae6030000000000000017a6d1089a09e0c227,
                0xb3d30660514017ec49040044b251d0926b266574007c0007,
                0xc4604000116d466122fd5ac5c1040029cd657e0633399db2]))
              (.leaf 207 (packHex 0 [
                0x180000000,
                0x2baeb714e8c862ba99583a784c0d10418d0213ee66050,
                0xdfd46003ad15affc70efa50ac0a8c050924,
                0xa082e69c4c7b5fcaaebd23c070047800c34100c00ab7f8b9,
                0x9b5d96f1cb000f0000ec8c0c006d33a7401124cc64000000,
                0x8c306001afd7b64601dfa35700860003b8d42cee80cad046])))
            (.node
              (.leaf 208 (packHex 0 [
                0x180000000,
                0x2e1b94603fc0c53d37abc7f8c0989f0c780a8fbc5850,
                0x1ba0d01508b7089eb05a3f07205f001efb8,
                0x9080bced1272e650de8368005002d0005ae0e0c005cad8ce,
                0x50b4c49327000a8000850a0c0038b91a4c8c5576c6b80000,
                0x6030600010f64a2101ac231cc086000214bc1db2efcb640e]))
              (.leaf 209 (packHex 0 [
                0x10000000000024c10c5dfbacce3ab2a0d0f3b40c,
                0x8eb159e1a6e3e6030000000000000004fd47e531157f2576,
                0x59b305c0460012a94904006ceef935b1013d199400700006,
                0x94504001c70e857496bae87441040002103018b8cc26b5d2]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 210 (packHex 0 [
                0xb00000000000221ded125079b3a,
                0x65be88ca8b02c3244550491bf9828000000000000e257136,
                0xd6184411cef26b9640787007b004b8e25890000000000000,
                0x78b1801068e59032e5f6fd07e06d40270a8910000000000,
                0x312418905bb671fc21b9e08c06100142c901c15cf1,
                0x22745f808c0cf88098056000a6c1c300111a84cb9b67caea,
                0x260002b11830035d9da584b2ffeb5b300100000b2143,
                0xe1cd638dd3654f57b00001706180014709468d13f89b1,
                0x7820c000f4d9f762e5f6a69bc08b0004d0a6ab139cc29bc2]))
              (.leaf 211 (packHex 0 [
                0x80371fa9,
                0xc021a092adda0100082000d2a3810008ffb18ec5ad3e58d2])))
            (.node
              (.leaf 212 (packHex 0 [
                0x100000000000e5937937f3ec4caacab17dcfb603c0e,
                0x1201ca22a359e6860000000000000011fddd7978cd68f25a,
                0xbe0906a056801a7e89080049432df772ad5cc28000800008,
                0x5060800185c52fa086cf7305c10800123cdc8fa3f66e0462]))
              (.leaf 213 (packHex 0 [
                0x9000000000000016f57a545cd54a66ab5,
                0xdc390a80a5004daf0a0c007a8c9d0918cbe599a800c80011,
                0x460c00428af848eb3fbdefb410b000220a5c9ee0dec5bc2]))))
          (.node
            (.node
              (.leaf 214 (packHex 0 [
                0x8091892b,
                0xae022c385bed012009c0011d2381000d94f5c79de393a118]))
              (.leaf 215 (packHex 0 [
                0xa00000000000889545e2795f98aaf8d8,
                0xe52702c33046b04b8e098240000000000003dc1bedab829,
                0xa468d6edb7bc0786b0738043f2c5880000000000000058f2,
                0xeda06e4367b3845307005e401e8dc90e4f7fe05992d61c,
                0x73f7f407404d000dbd10180c88c73e03c19a109fa807803e,
                0x62d1c30034c70844a548ad3e8b0019000163143004c64,
                0xb388b0bc23edd40000278814003a36660d4f741499680000,
                0x4430a0009b0a201e51cc2556c08a0004908d5c54a4d365b2])))
            (.node
              (.leaf 216 (packHex 0 [
                0x180000000,
                0x761119db5a44c66ddeb9e3fc0807b08c205dc785850,
                0x8277162bcb17adaaecbf905c046c012f28,
                0x908038923af6b78fe8e436c0440238003d40e0c0088d2cd4,
                0xab88a4e7ce00090000630a0c004d9fed8820f01b0f300000,
                0x50306000994e44543fbbb2c1c08600023c33e55affc70226]))
              (.leaf 217 (packHex 0 [
                0x22f1a052d175def11605203e0294007c248020,
                0x1eb4c7d9557ede4a78000050182000397f907f3fc398382])))))
        (.node
          (.node
            (.node
              (.leaf 218 (packHex 0 [
                0x600000000000001c86eb6006d329785b2,
                0xd99d08c07f0032284a0800997b7eb0342a8abc5c00a8000c,
                0xb460800250b72639177001c541070004b83f87b1d1de0812]))
              (.leaf 219 (packHex 0 [
                0x1200000000000e576b44609c66e18269f2bd0605c68892,
                0xf0a12963040000000000000261952ddc5f1d0f246061af86,
                0x606c203cefc507000000000000001bd263167716b6b6e043,
                0x9106404f80170a490c33c364a0df85cfeff09c06003a8008,
                0xb610140220eed5632d8d212a400158001a58c140043be35d,
                0x429940df7b000780004f8a1401b21403afcf33c904200000,
                0x7830a001dc047a0b9dd0f0fa01090002a722f029349324aa])))
            (.node
              (.leaf 220 (packHex 0 [
                0x900000000000b14ddf0749755af979aae86ff03642866608,
                0xc160982000000000000075a947c4e96480dd171fc43c0807,
                0xe09140639d2587000000000000004a76d4bef85f5322bc34,
                0x2b07806700236ac90cd5cdc9af455818760eb0070049000c,
                0x9790140171fa1aac38b2362f3801980023d0c1400452b616,
                0x7c01677d6f00090000658a1402fa047056ccaf1695680000,
                0x9030a00207452ae209cb43bc4109000302876f323e76e864]))
              (.leaf 221 (packHex 0 [
                0x78000000000000d00bd84,
                0xe1b84cae498a83f580f0de0f28093760b180000000000000,
                0x5fc8d9ab4855f550b75fe08c05f8013bf90240019448ee,
                0xc01ed56e7800128001528c28013f778ddca57d247fe80000,
                0xb43120041f2607c18886669940910002002c64e731720372]))))
          (.node
            (.node
              (.leaf 222 (packHex 0 [
                0x1000000000003,
                0xc14b005e958f19eb477cdcfde060720a580c489e30380000,
                0x5fff84ed509e42d72a362299865069e03ad965060,
                0x37d995fd203882310e807058043c0119f0,
                0x90a0f88a8d9677f5a1e097004c02b0005468e10002f7c75c,
                0xb413284d12800d8000ca0a10009de7eced8fa464f2100000,
                0xf040800091204784125eac2b4108000d19712617bf823836]))
              (.leaf 223 (packHex 0 [
                0x38000000000008c4b90ef76f597519f1,
                0x4978d813130176c130818b0c00000000000000c633f20b1c,
                0x9feb8f0901e20fc0dd004f971214a5b5ee2f83406653eae8,
                0xd00820014cd202000c0bcf75a99c77ea8400260002b8182,
                0xc75b0d78cd8c8e74400002d081000eee084baab176bad,
                0x2820800025cad49b221299b08087000260ec25f13a5592ea])))
            (.node
              (.leaf 224 (packHex 0 [
                0x7000000000036403e5cd8cf6a175e0873478f81d2623dfc6,
                0x57bcc1a0000000000096943c37e27cc02f8e68449260545,
                0xd87da07c11e2c6000000000000159e963c9442cc910e0029,
                0x5b87307f404fe3650b00000000000000f292b6cbdf6822dc,
                0x37c4ab08e080c033708a1400000000000000170e874d1956,
                0xecae7496f20ac08280211f122545803b151dac1eb100e00d,
                0x84001553204015878bcdc4538b84cc30100086000dba38,
                0x8010f04b639d995229c10004200046a307000fcd92396b82,
                0xa99d3e002200016c287001a670a6cc9ef84e8de00003a103,
                0x8000b49900c4e46807d5000009061c006ae9673d906bcea4,
                0x4820e000573a311bd3c4ed11808e0002b0ef69b0bd98594a]))
              (.leaf 225 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 226 (packHex 0 [
                0xe000000000181c1,
                0x403705bb31f0281f9ea08b03a4c87ca0c267e18300000000,
                0x4647d0b99f4c4329470db74c0807307fc0507b658a0,
                0x6b710decf63fb70cacbc10560418010a8c,
                0x910038f3c1af7c45531f7a80400218003728e20025cca0a0,
                0x7b1983cb9800880005b0a20008666c1c7c3968793f00000,
                0x4830e001179ad52a2a01f3b1808e0004b1a5984abf7c97aa]))
              (.leaf 227 (packHex 0 [
                0x1c0000000,
                0x7428a09d500b2bda8b13304dc098990bd609afbe5860,
                0x46ebfe5d8ffcee87c5f89d08006f802863c,
                0x90a5a817b9a5a9282009474068041800a869010022f95d7d,
                0x43f1ab1e90801300015f0c10002380ac5a9d6e1239f00001,
                0x6c408000d17aff1f72fc0a10c10700023b795c7eb2b08e56])))
            (.node
              (.leaf 228 (packHex 0 [
                0x1000000000005,
                0x9691b62e95afe07ce9fb06652060738a8a0cabfe30380000,
                0x2be7e99b396f2ed2411eb0e86606ba03c7085060,
                0x5d4f9386c27644282d0fb05a0448012044,
                0x90a0707f6db748527b6631c05002b80055e8e10002332cf0,
                0xf1ab1ecad2800e0000cc8a10006779cfe5046cb52e780000,
                0xf4408000a0450412250baa528108000266cdc147c93858b6]))
              (.leaf 229 (packHex 0 [
                0xc00000,
                0x1b28e0d13e96ac594be9d046030c00a2bc8120,
                0x8ce2aaa900524c0f7c00005a1910002b641d6a477c05c32]))))
          (.node
            (.node
              (.leaf 230 (packHex 0 [
                0x9000000000015888b993bea52dc66587031310364406a189,
                0x4a3a1820000000000001caa581bf2740767bfed1151c0888,
                0x1095e068ea65870000000000000023679c194ab4498c5b5c,
                0x5707a069c02506c90da76932fc686faff00db407404a800d,
                0x1110140111f4cb38683ee760f801a00024e0c14004863ab9,
                0x9c092dc0a680090000680a140223563c97cdb17d0df80000,
                0x903080004b5591e925d8d7a281090002f4e0ea6588bebbec]))
              (.leaf 231 (packHex 0 [
                0x1200000000000e5b321b2e9c291e7a20c6affe05c6c099,
                0x60ad0a8304000000000000056cdcbc82a93ad9d2f9ecc686,
                0x90704040d965070000000000000012153d48856764f22484,
                0xef06605200184d890c38bbfaf24b55dc0eab0806403c0009,
                0x1b8e14061963b8989baf3f43580160001b48c14005d1fabc,
                0xf56f13b4d80080000518a1400556aa61e4c13e59cb80000,
                0x7830a002ca71e4e6937a785bc1090028ea64e9a0050c4f82])))
            (.node
              (.leaf 232 (packHex 0 [
                0x20000000000002c8151e50a33152fc0251fb1c09,
                0x8e0ab60832da586000000000000000325da68430f080cae,
                0x7b4b03e0294007b9080800201477013329748790004c0003,
                0xa0508000e3c5dba810cda97e41090003d05a8dec2170f100]))
              (.leaf 233 (packHex 0 [
                0x1000000000000,
                0x12f133a2b2915dc501ab487740989d0c3a0a3af05820022d,
                0x3fddbe3af86648002a000206284000411b1a127a01f73f2])))))
        (.node
          (.node
            (.node
              (.leaf 234 (packHex 0 [
                0x1400000000004763d89fa411,
                0xee9ad5275ce3fc0d0fa178c1e77d46040000000000000072,
                0x37e6923886583c512173084076402ca9c90602b50fc29648,
                0xc0c7017c0440250004178e0800841bb7cd6e1c223e180001,
                0x7c4040016e24417c8b3e5e7cc0850002ee28f2272a61004c]))
              (.leaf 235 (packHex 0 [
                0x14000000000093f691f2227ec5b9ab,
                0x10a0c5c605c6c09920acabe304800000000000061388afd1,
                0x65781a64834d1587107c004c806508000000000000003b29,
                0x83e74421679d2cd1c90760644021e4c90f2a3a980886190f,
                0x917f9c07c051000f0410180512930e57afafb14aa8080041,
                0x6a71c2801214985f62c479513b001a0001791428006e1,
                0x8ec208f9a391230000298818015d031071c820968ac80000,
                0x4830a00160fc98ebf2b94b69c08a0003552fba3684b8491c])))
            (.node
              (.leaf 236 (packHex 0 [
                0x18000000000000a5d49794179b5e04f411dd040888409,
                0xa806e592584019927a332c8c47662e602401300021f47060,
                0x3eb68540415f135b28000028186000217cccbc367c2dc46]))
              (.leaf 237 (packHex 0 [
                0x90000000000000d4ecdfb74be8217de22,
                0x46630b40b3c059904a0c0149c3310ffcada6c40400d40012,
                0x9c60c0338e03617ead51cbc5810b00046ef52951e2f57ca8]))))
          (.node
            (.node
              (.leaf 238 (packHex 0 [
                0x20000000000000aae4cc0b9f910ca08496fd9,
                0x869070c0415ce503000000000000000184424b7615040beb,
                0x8d0503201e0004934704001f0680c768b120534400400002,
                0x8c5040001d4cd4bd714c59dd41040002056513f281a7bf8e]))
              (.leaf 239 (packHex 0 [
                0x2fe811a6a0f3fe2bf5d14046031800a7ec8020,
                0xae008136408f46dac00005c182000b710570a8efd5975e])))
            (.node
              (.leaf 240 (packHex 0 [
                0xb00000000000bd585355477b4a3,
                0x4e3752ba7b0303744f305b51f1828000000000001e81b7da,
                0xae86f6b47ef67219c0807a08ac05c4ca5890000000000000,
                0x78109c31dbd96430ef452f088079802ea50910000000000,
                0x3576785a5afa2f384b1d609406a801792901c2df86,
                0x5a52f81345ca000a005d000be91c3001be2d68733fa0a75,
                0xc4002800030218300067288bc237c85387900110000c2143,
                0x1773e31f03d371fad30000188618006883ec2cad59288f,
                0xc020c001606c973d73f44738c08b002adb7b56c44f3d26c2]))
              (.leaf 241 (packHex 0 [
                0x10000000000000032cddb4198,
                0xfef18b66a6d3848041c01aa3e502000290680e3836397322]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 242 (packHex 0 [
                0x100000000000008d82ee478d,
                0xc265f67683d540908e0aaa0823dc5837ceb29f8a8524516,
                0x1b3a03e0290007aac804007ab6520a0ef06d4298004c0003,
                0x9c50400096722d0f0299e9f64104000245bf2b3da77f308e]))
              (.leaf 243 (packHex 0 [
                0x100000000002079c9470e291bfa5d222aebbdc0e,
                0x9271d982c98686030000000000000013a0024b0ea173633c,
                0x188906c058401b74090400354dcced425caa9ec400840008,
                0x70604001fb327a03e6620fd381040051ab3bc6d71ae28652])))
            (.node
              (.leaf 244 (packHex 0 [
                0x1000000000000,
                0x2fe059fb058bbfc453248b34c0a8b40ede0e289a582001e2,
                0xd4734049a528660002e00026028400055568e0f28e76b7b0]))
              (.leaf 245 (packHex 0 [
                0x30000000000038109440d32cc503af6e978ffc0c,
                0x8f717321db63e60900000000000000048b2c304b2aeb860c,
                0x770305e04980143d090c003d030504cb4371757800740006,
                0xe450e00387a6f664413a343e410c000422eda8d55e983512]))))
          (.node
            (.node
              (.leaf 246 (packHex 0 [
                0x300000000000000262e8a71a2826252d1,
                0x965f0760658022a54904001d6dd889e64c6a113800900009,
                0xdc604001ab460a5ac47bec4181030002f3edf18f62b25878]))
              (.leaf 247 (packHex 0 [
                0x3000000000000002ece2765a7b716fbae,
                0xd7b707406340214089040025336906a01ddb98ec008c0009,
                0x946040008f4ce4a7c99e06400103000219920c44870395ba])))
            (.node
              (.leaf 248 (packHex 0 [
                0x2400000000001103482cec399759b276ba12540a0a,
                0x90d940c2cd65880000000000000301aa6e5467134b7c1af9,
                0x9d0a80a5004db74a0e0000000000000002bca4566a5db9b6,
                0x203a760a807d801f0110184524cd64f02269e792700a805f,
                0xc5e1c28018afbbbfb6ef5021000024000277182800eb5,
                0x91b35e17adc8cf00003e881400f003618b8fea8006680000,
                0x6430a001ece08fd1d1ddaccc8089000650b370271ceddca8]))
              (.leaf 249 (packHex 0 [
                0x2d040b70fb22a91d2f7ce04e038400cecc8020,
                0xa8e0b35b4bcd23f140000662020005e06329178c6ac458])))))
        (.node
          (.node
            (.node
              (.leaf 250 (packHex 0 [
                0x400000,
                0xbd96f10049cb49b1cc80fb078067c023ce49040,
                0x1ca4b341309406648c0000aa20500057e2194615a4cf752]))
              (.leaf 251 (packHex 0 [
                0x23e1791acc410cfd5fc6003c02800075948020,
                0x495be34770afb25400004c1820002bdb4ca8c4d9f33c4])))
            (.node
              (.leaf 252 (packHex 0 [
                0x2000000000000,
                0xa138b6fd7d82bf15a71d651e60545e07e907dacc2c700000,
                0x10b5ddfdc3186e786a4a41e855053a027b0450c0,
                0x8c4ffaff1acf31f1b911f04c037400c888,
                0x814013255b1b29cbc63cdcc0440248003f50e2402ca8733e,
                0xe37b690505800c0000a00a240050703685aa59f633e00000,
                0xc83120002cffa4857e0f2d2fc1110002d9737b801553cc48]))
              (.leaf 253 (packHex 0 [
                0x1800000000002,
                0xeac87f420f8add87553ea80440b8d512d61503606030020e,
                0xc4ec7274cf7eed800340002e2286000cb32543272e90d346]))))
          (.node
            (.node
              (.leaf 254 (packHex 0 [
                0x38000000000015a0251c200552984c21,
                0x9a2158141561bb8193340b0c000000000000016119e8abc5,
                0xbcd15c161da21180fe8064ee92150d91c867b72ec5a043d8,
                0xe00920019442020006c285f9eb86679b17002a000329182,
                0xfe69b615a2a70a741000032881000251f6cbe12510bec,
                0xe82080006b19345362e5b4cd808700042652022844262b5e]))
              (.leaf 255 (packHex 0 [
                0xd000000000018e9bc99b4c05a69e9cdfab63702e3444,
                0x9585058a9630000000000000ed2fd7a33f163b507173991c,
                0x887f092a06543458b000000000000037edf072e361394aa,
                0x5b6ab109a092c03fd00a14000000000000000945f6f53d5b,
                0x3984fce560bc09280283612258ceee09ce645b07f92d00e,
                0x920019572040516acf3a4911fe0d50d0110092000ff638,
                0x7005286b3904ee90cf76a004800050830801e0ec45764ea1,
                0xb5728000240001942870057de44bc30c4ac1f8e00003f103,
                0x800d3e2cea64c55af18f00000a061c0039ea64fcb9d487de,
                0x9820e002281b74551c29e78d008d0003fb8858b3c3fae4e6])))
            (.node
              (.leaf 256 0)
              (.leaf 257 (packHex 0 [
                0x300000000,
                0xffe6fbbfb4be7342bca91694088800934065eca58a0,
                0xef28e046d5801f44043ad05e0498014360,
                0x910054a451c4350fbbb317c0440248004018e1c002e87abd,
                0xa640d9ba1b80090000658a1c007982223292bd9f51780000,
                0x5030e000eca422ae049b6c41408d000292c117c58934d7d2])))))))

/-- Kernel-checked Algorithm 1 certificate for `194 ≤ b ≤ 257`. -/
theorem certChunk_003_ok : ∃ node : CertNode, verifyNode node 194 257 = true :=
  ⟨certChunk_003, by decide⟩

end Papers.arxiv_2406_06191
