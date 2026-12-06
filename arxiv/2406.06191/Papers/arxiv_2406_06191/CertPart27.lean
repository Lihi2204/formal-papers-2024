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
# Algorithm 1 Kernel-Checked Certificate Part 27 (`6210 ≤ b ≤ 6529`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`6210 ≤ b ≤ 6529`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_097 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6210 (packHex 0 [
                0x200000,
                0x7fd76317a78fd60d474e99e2d1f62f683d9c3c8020,
                0x2928cde32bdbafc1300002ae182000443bdf29b0fe0d28a]))
              (.leaf 6211 0x4ba123e6e2d18da92))
            (.node
              (.leaf 6212 (packHex 0 [
                0x2000000000000003ef4e6f,
                0xdc6e7102870123034a01265e3020016161f83de92db0846]))
              (.leaf 6213 (packHex 0 [
                0x5eb91749c607d2ff726a8034400b7,
                0xc502000eda9c55cb3acddcd010200048c91ae9d6ed6f432]))))
          (.node
            (.node
              (.leaf 6214 0xdb8efd5113cb697d6)
              (.leaf 6215 (packHex 0 [
                0x800000000000a3,
                0x4a574bf6b31618d9eb124ea2ac3748322e5900f50756edb6,
                0x63ca0b117a005c0012878a0800322a233d038b5086980003,
                0x6830400111f6a9c73af92ad8c0840002ee839b3ec148ceea])))
            (.node
              (.leaf 6216 (packHex 0 [
                0xc0000000000000111b5ba6e889,
                0x749cbcf7a8c0d18049020c0801094fa79c8b0fe36a080008,
                0x884040004037db47386c7874c083000392d4d2d8996ba874]))
              (.leaf 6217 0x3ef1dc8b3fcfa1bf2))))
        (.node
          (.node
            (.node
              (.leaf 6218 0x10003a2fc75960f4c12b2)
              (.leaf 6219 (packHex 0 [
                0x80000000000040d7644964fc,
                0xa3550368ef3b8b40ed40e1a9c40100032572091cbff74b0c])))
            (.node
              (.leaf 6220 (packHex 0 [
                0x1000000000000000dd78fa,
                0x2796b12d527c35b029800c5c430100035c6d579bced53c40]))
              (.leaf 6221 (packHex 0 [
                0x203d3b,
                0x8f0724139a2836200bc00184028300114187621ac594acb0]))))
          (.node
            (.node
              (.leaf 6222 (packHex 0 [
                0xc00000000000002d97d54f5996,
                0x4eba48268e410380682d0c080002eabf501490df5d80000a,
                0xd040400686976a970b20438f80830002ade4c050a45bba9a]))
              (.leaf 6223 (packHex 0 [
                0x800000000006b15bab013658,
                0x7af9f23e47e690518fe21a9604010008f5e48000d3040586])))
            (.node
              (.leaf 6224 (packHex 0 [
                0x300000000000445c7a7ae5f1f718c340c,
                0x6b971be282c2ec72880413f3efdbc0cd0509693401bc003f,
                0xec502001706ecd5e8b0cea0e41030006896306863b3f28b4]))
              (.leaf 6225 (packHex 0 [
                0x138b86,
                0x6f22a8bbe3659be0146003c76281000387b05926b0f4f24a]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6226 0x41cce65b96083a72a)
              (.leaf 6227 (packHex 0 [
                0x20,
                0x45312534d78eec68400046c2010003d6620aecb60cd65a])))
            (.node
              (.leaf 6228 (packHex 0 [
                0x10b91c,
                0x536f5f7b65c30e400c6001aa0281000298a0aa3c36379f34]))
              (.leaf 6229 0x10003c78ea12067449572)))
          (.node
            (.node
              (.leaf 6230 (packHex 0 [
                0x40000000000000058e338283479b8c3ebeb9e06d40271,
                0xac602000dca4a71840a636f241020003d5f273bd5b4a3f0a]))
              (.leaf 6231 (packHex 0 [
                0x120c20,
                0xa8768f9bf25b6a01600044ee281000aaa10778cd4bf9586])))
            (.node
              (.leaf 6232 (packHex 0 [
                0x200000,
                0x12a5fe138fe3415b5fd6684dc922a36444d32488020,
                0x92aba8bc534de7f080002fe1820004b66923e39b6f3566]))
              (.leaf 6233 (packHex 0 [
                0x10000000000000001db274,
                0xfadfea9cc6cf7f701be0066043010004cc7513fb34fe09fe])))))
        (.node
          (.node
            (.node
              (.leaf 6234 (packHex 0 [
                0x80000000000068e02448d654,
                0xe5857e916bfc8b80f5a0ef0604010004a8756d26b1e10c22]))
              (.leaf 6235 (packHex 0 [
                0x20,
                0xe63b374aeae3ecf3b8000ad620100083a2ad230fe16a7aa])))
            (.node
              (.leaf 6236 0x1000464e50a61cf561a34)
              (.leaf 6237 (packHex 0 [
                0x2400000000000006c7171850c0f,
                0xf597286655410f80702b8c18019cef5e7564cdc39d18000b,
                0x5c40c0025d41a4f23b77c722c08b000cda9a46fe1f71ac56]))))
          (.node
            (.node
              (.leaf 6238 (packHex 0 [
                0x80000000000002a20974f0e9,
                0x7eb44591427f85f061e033a38381000252f162be99093f72]))
              (.leaf 6239 (packHex 0 [
                0x140000,
                0xe2ed11f20f8478c64344ebc14708a2c0bf0932020,
                0x1ac38e8fbdbe2c8dc05347818a0083c6181,
                0x804153a676a24fbcc7b70002d708080016d3fc0909e3ed58,
                0xd0204001944ac24d56fb12efc085000447c09bd106a54912])))
            (.node
              (.leaf 6240 (packHex 0 [
                0x24000000000007b1dfafab1b,
                0x72b499bcad2cc59876407033920400000000000002185b4,
                0x7945018654f81eb37857055e029826387000000000000000,
                0xe99d767869df419c0ae2501f2007ada306051adf797ca292,
                0xc0318a00b40016b8285000f9ebfeb20d6a53d5600021a102,
                0x8012f5e6802f3a2075260000318614002a1f038d655c3297,
                0xd020a0088453e543873c128ec089000edd1086b2ca444e06]))
              (.leaf 6241 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6242 (packHex 0 [
                0x100000000000000,
                0x306a6d41238c44779c0960215c15780a6108e181fbd9c8c8,
                0x4075e47655802d0005ae8a1400f2729f8bd29e03f9900001,
                0x8c30a0014736587090340f01408900230bc275ed758cd596]))
              (.leaf 6243 (packHex 0 [
                0xa00000000008bcb647d7bfda448e02,
                0x6149a6e38451605f8f0901000000000000000aef4ff70e04,
                0x32261d608f40c50041e88c0c06afa411e16c6a71ace80016,
                0xb8406006645c29f24146e54bc1050002facbd0a7a286202a])))
            (.node
              (.leaf 6244 0x97a27b7946e2a6d20)
              (.leaf 6245 (packHex 0 [
                0xc0,
                0x6a9c5f58c468821bb00005ae20b0005c28723933c3ac69c]))))
          (.node
            (.node
              (.leaf 6246 0x3728301634b51b75e)
              (.leaf 6247 0x21809b093e0beaf7b0))
            (.node
              (.leaf 6248 (packHex 0 [
                0x300000000000251256d8854e21cc7b8a3,
                0x8bb115a1c1c19c9788040394799ef6b98db0bd18015c002a,
                0xf45020004ff2973e1ae846dd4103000747e878aa8146fed0]))
              (.leaf 6249 0x4c80e432bafa1b8ec))))
        (.node
          (.node
            (.node
              (.leaf 6250 0x1000677adf1400eaf2016)
              (.leaf 6251 (packHex 0 [
                0x400000000000000ba2ab16e4cdbe0f50507d6082c034c,
                0x6c602000d2fa16360cfe592141020002631b133d862ab50a])))
            (.node
              (.leaf 6252 0x1000316aeafa0626b9d1e)
              (.leaf 6253 (packHex 0 [
                0x200000000000000011923b,
                0xe966fd1d15b9a4b01be00662230200066aa38ce5666312e6]))))
          (.node
            (.node
              (.leaf 6254 (packHex 0 [
                0x20,
                0x1f7f0fff8d8432002500011ce2010006387d3ca98867b65e]))
              (.leaf 6255 (packHex 0 [
                0x200000,
                0xada2a08486cc443448a2926913217bc1374387020,
                0x162645dad2e681c4e800018018200047b3136cea7d5c8d0])))
            (.node
              (.leaf 6256 (packHex 0 [
                0x11a70b,
                0xcdc1c9978bf196013200368c28100025bbde69f0c114f6e]))
              (.leaf 6257 0x47d72cb6300558010)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6258 (packHex 0 [
                0x40000000000000002aae8ceefa6218c0c59d6033800b3,
                0x5050200116d56929650c7401c102000743022d52f6642b90]))
              (.leaf 6259 0x638e47a3e3d233652))
            (.node
              (.leaf 6260 (packHex 0 [
                0x100000000000002d38c23d3ff,
                0xbd48dec25cf58620666037a0038200032a8adf891e89c8f6]))
              (.leaf 6261 0x200031310aa22fa2f1022)))
          (.node
            (.node
              (.leaf 6262 0x3335d039d1a63e02e)
              (.leaf 6263 0x35bc2c0e622ea8888))
            (.node
              (.leaf 6264 (packHex 0 [
                0x200000,
                0x1d1f6c16d4a06fe50d6b06ecd51f02e983bdc208020,
                0x8b2c7111540721f140002a218200022acaf9888c29fefa]))
              (.leaf 6265 0x49f1f3d7a73e443a2))))
        (.node
          (.node
            (.node
              (.leaf 6266 (packHex 0 [
                0x2000000000000000115916,
                0xe958d2c3b350581019000551e2820007396dd2595af6e24e]))
              (.leaf 6267 (packHex 0 [
                0x40000000000000007925d06594510418b604e0464012b,
                0x846020008d9fab51c053257741020004fdea0aa87d9b0680])))
            (.node
              (.leaf 6268 (packHex 0 [
                0x2071a2,
                0xf165b353dacabd200ca001b8a2830002f856a47252bb8890]))
              (.leaf 6269 0x10006a2d932474053bdbe)))
          (.node
            (.node
              (.leaf 6270 (packHex 0 [
                0xa000000000007af182c581c6f41b66,
                0x5e399962e43de83c96c9010000000000000008e949dab144,
                0xf30e76a0b6c09e802dc48c0c01b1b13d13805ce589b80011,
                0x48406001ace67640536739a1c10500029c02a94eb7365362]))
              (.leaf 6271 0x91b742614e5a51792))
            (.node
              (.leaf 6272 (packHex 0 [
                0x400000,
                0x15d0cd631558a4395b78255b0e00f640976b07040,
                0x4303a38c7d416c114800010c184000262a589be901a10b8]))
              (.leaf 6273 (packHex 0 [
                0x8000000000000b,
                0xd5d9c43432d0e9f978247de27030d028c400e0d37305e5b0,
                0xedef12b51c0053800fd90a08002c1ceba4261c17c6380003,
                0x14304000c0dfa89a2f7e1b85408400026acf866cf951189e])))))))

/-- Kernel-checked Algorithm 1 certificate for `6210 ≤ b ≤ 6273`. -/
theorem certChunk_097_ok : ∃ node : CertNode, verifyNode node 6210 6273 = true :=
  ⟨certChunk_097, by decide⟩

private def certChunk_098 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6274 (packHex 0 [
                0x100000000000157d16f4093a3,
                0x5791b831dc9e8d2126e1441fa4020008d52e54cf598886d4]))
              (.leaf 6275 (packHex 0 [
                0x119720,
                0x856a00a44ba9fa00e80022602810002fcaf0e5ba85a655e])))
            (.node
              (.leaf 6276 0x201ea87a06c44507a)
              (.leaf 6277 0x10003b6663c2ab00f901e)))
          (.node
            (.node
              (.leaf 6278 (packHex 0 [
                0x200000,
                0x3a4b8a1e48bffb0d1d20d30a409e00484f07020,
                0x135b2d929a43d588840000b818200021451d8be99bcf694]))
              (.leaf 6279 (packHex 0 [
                0x60000000000000710e4cf9daee610,
                0x597f343e1a01bc80feed8e080088ea95187115f4dc880013,
                0xa04040035ffeae7d2630492240830008a9f39e63b85084ce])))
            (.node
              (.leaf 6280 (packHex 0 [
                0x2000000000000000125980,
                0xcdba548243acdb70174004ba2282001578f4412adc4966ba]))
              (.leaf 6281 0x54e28a522607c44f6))))
        (.node
          (.node
            (.node
              (.leaf 6282 (packHex 0 [
                0x10000000000000009bdbcb,
                0xfa31f0ba8a5e45f029e00c91a301000ca8a41abbd188de7e]))
              (.leaf 6283 0x11fc323eecda6f48e2))
            (.node
              (.leaf 6284 0x1000461652e3b4bb1eefa)
              (.leaf 6285 (packHex 0 [
                0x302755,
                0xf50675f20d843a200a00012aa285009872fc69be7e5664a2]))))
          (.node
            (.node
              (.leaf 6286 (packHex 0 [
                0x800000000000016bc359ff4c,
                0x5a3792e7f5b5854051c0263a03810037091285206c4fef66]))
              (.leaf 6287 0x230e04453c8d89a44))
            (.node
              (.leaf 6288 (packHex 0 [
                0x4000000000000000ab80c2e94636845b2930605000174,
                0xec6020021936d6b5e22e01fa410200517c496643e757b480]))
              (.leaf 6289 (packHex 0 [
                0x8000000000000aa589d46db6,
                0x46888bb5b7d786f079a04a1c4381000316cd94825c2ef6e0]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6290 (packHex 0 [
                0xa000000000000d92ab71c48b926b22,
                0xad72f2e2402b682181f8e10000000000000001c22d7c6710,
                0x43de580ccac077001c7e0c0c00379f3d0a26edf82578000c,
                0x1c40400015b126cf43eb28340105000b46cab2f8f7c98daa]))
              (.leaf 6291 (packHex 0 [
                0x30000000000021794cc919aeeab897cda,
                0x9e7d17c20282042fc804082c99617759225c8d24017c0031,
                0xdc502000e993f8e5a90b0f2f01030002986932502bdc9f7a])))
            (.node
              (.leaf 6292 (packHex 0 [
                0x600000000000043b29f9a18104d0b,
                0x934f43561f0237817eed8e0801f774389602a50493e00019,
                0xbc4020013246bf02423787670083000267f241d62bbc641a]))
              (.leaf 6293 (packHex 0 [
                0x80000000000000,
                0xa2bf9d9d790230edb5b521e1941a680ea6d8e0cac4f29052,
                0xde95ff0d97803480075b0a08002aa1deb3f83f9da8080001,
                0xd83040003cb1d802026bbb90808400027fae5b71d6f4af1a]))))
          (.node
            (.node
              (.leaf 6294 (packHex 0 [
                0x80000000000072,
                0x9ca396a6f485b89a36d53ae33847f84dddb100dd4818d8df,
                0xce09d1d2a500700019bf0c080065d7455ee827e9da280004,
                0x40304000b2eabd7999702c73008400200e5764fb5e86c6ca]))
              (.leaf 6295 0xafc0be0b26a978562))
            (.node
              (.leaf 6296 (packHex 0 [
                0x100000000000000046eae1,
                0x14dbac623f7818f025800a6f23010002f30c58b7cb00c88e]))
              (.leaf 6297 0x553d6e9484b9e4ca2))))
        (.node
          (.node
            (.node
              (.leaf 6298 (packHex 0 [
                0x800000000000024d5eb79389,
                0xf31f2fd3e21e869070e0416863810004a89c298de9b920ae]))
              (.leaf 6299 0xa3e2b2fdfd26643c0))
            (.node
              (.leaf 6300 (packHex 0 [
                0x8000000000000000866a045036e2bc9af77ee02800075,
                0x445060024009eb31eb26aaf74105000339f0ec4e539b2c74]))
              (.leaf 6301 0x10666feb66c67f9f06)))
          (.node
            (.node
              (.leaf 6302 (packHex 0 [
                0x102f39,
                0x834bdc0062245e600c4001a362810002726834edb02811d6]))
              (.leaf 6303 (packHex 0 [
                0x6000000000000121e4c259442558e,
                0x24c7b9d61b01d181137e0e08000afe8f6144176c0e180014,
                0xa840400114250800fe9a9f08c08300049dcd6362da211fb0])))
            (.node
              (.leaf 6304 0x10004eecec861965b33a2)
              (.leaf 6305 (packHex 0 [
                0x40,
                0x332240ad60c29cf6b00007b2203000211836b268ffde1de])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6306 0x430c0d0aa226903b6)
              (.leaf 6307 (packHex 0 [
                0xc000000000008eb,
                0x4b3a0431158476b58f47de2b438383395b10140000000000,
                0x3174f8c5ccea07dd86272c0c68042910c100d07fab9a,
                0x9edde5107f802b80055e0a0c005d72c89d682c2409b80003,
                0x743060055dc4cbe389ea6c2d8106000daf5766ff5e2d319c])))
            (.node
              (.leaf 6308 (packHex 0 [
                0x113054,
                0x74665eef80221d6013400373e281000244df150ee1932f22]))
              (.leaf 6309 (packHex 0 [
                0x800000000000008d1e36b5f5,
                0x935b8eb13efc854051e0265e63810002de1379ae3fee0f84]))))
          (.node
            (.node
              (.leaf 6310 (packHex 0 [
                0x100000000000000071e53f,
                0xfac9b8058e0fe2f02aa00cef83010003fe5d3012526dbefa]))
              (.leaf 6311 (packHex 0 [
                0x20,
                0x163986bfbfbd75942c0004fc2010003adc2b7d9c51e0c4e])))
            (.node
              (.leaf 6312 (packHex 0 [
                0x60000000000000a16d575b9d1e004,
                0x646997be17818100c8fa8e0800375d2a2e53c7b3e2980010,
                0xbc4040013301b46e946d82d0c0830005ed17bf0c5f838da2]))
              (.leaf 6313 0x9ae267d8d6f8d7d3c))))
        (.node
          (.node
            (.node
              (.leaf 6314 (packHex 0 [
                0x200000,
                0x3d78ad8086c127e01a6c9f90d40e440855607020,
                0x14d2dc6ed8507eec40000fc18200069fd0349eee9a65b6]))
              (.leaf 6315 (packHex 0 [
                0x10db67,
                0xaaaf4f85ac1d68800ec00235a281001dea0444be2425ddac])))
            (.node
              (.leaf 6316 0xa13353eb37e189f6c)
              (.leaf 6317 0x2000443b20365812ddcc8)))
          (.node
            (.node
              (.leaf 6318 (packHex 0 [
                0x60000000000000b2732be01c44362,
                0xf0e513ca1ac1cc810e708e08018099c68315f54048480014,
                0x68404001b2fbd8fc54abb61ec08300919ff4ee976d3c97d6]))
              (.leaf 6319 (packHex 0 [
                0x1000000000000000d53e9b,
                0xf2aca60b2277191027000b2283010004884502bd35ccc260])))
            (.node
              (.leaf 6320 (packHex 0 [
                0x20000000000017b3f3c0d8a0c120e0339685846,
                0x8836085bf42038000000000000174683c9edbd1d397005c,
                0xd38550530027308386000000000000000237f85a340cc3d1,
                0x9d05f01a2005bdc285015da8ae8173aa50165a0006ba102,
                0xf7afbba9310e2452100007e06100020cfe1d654ce7934,
                0x802080013f2be50f1eb23e1380880005149c2b0410e0a0de]))
              (.leaf 6321 (packHex 0 [
                0x80000000000000,
                0xfb2e3dc11bd9662e6c95f7e19c1b480f7500e0c268a432e7,
                0x6b43f3c88380360007a78a08003eeeaf2b0b6c77e6f80001,
                0xe4304000972a9aff775e73030084001039359f43c6c043b6]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6322 0x1000dd9a69359c4f1406e)
              (.leaf 6323 0x108b9c86cbd808d7b6))
            (.node
              (.leaf 6324 (packHex 0 [
                0x200000,
                0xabf842442b37801a35b9830aa0a7004f2a87020,
                0x1867e5cab52ed1054c0000c2182000c97e88b94ce0494ba]))
              (.leaf 6325 (packHex 0 [
                0x200000,
                0x7e80ece3975045e3e8f8f5d31521b501893c08020,
                0x69892bafea30b484c0001b01820006cb6abc9473245442]))))
          (.node
            (.node
              (.leaf 6326 0x17e5249488c3416684)
              (.leaf 6327 (packHex 0 [
                0x60000000000001eee311e66c6e163,
                0x9e64a7be23c2ae820e6f0e081cb09d22ec5fc2661b08001f,
                0xd040200151db1ae3f3a057f941030008e69994b4012169d6])))
            (.node
              (.leaf 6328 (packHex 0 [
                0x4735c28bb8e5222e6616c028c0078,
                0xf8502001f93789113ee0c27241020003da6e8fe8c66202cc]))
              (.leaf 6329 0x2c65e3a4023be0d8a))))
        (.node
          (.node
            (.node
              (.leaf 6330 (packHex 0 [
                0x20,
                0x1a243e1d19e03f764c00039020100029e93563ba570e4fa]))
              (.leaf 6331 0xf0564e28a25a39582))
            (.node
              (.leaf 6332 0x10002cc0820f466bc3f24)
              (.leaf 6333 0x20002c8d9250bd02b8cc4)))
          (.node
            (.node
              (.leaf 6334 0x4ff1aab53d758495e)
              (.leaf 6335 (packHex 0 [
                0x600000000000017676ab5bd195823,
                0xffb7830a1c01e9812b8e8e080137f1a534a8b012a5280015,
                0xd8404002f1ec626e43463cef408300023472666a9eecd576])))
            (.node
              (.leaf 6336 (packHex 0 [
                0x10000000000052b203c7d5747e0f97c,
                0x499b5263e85e10799b610180000000000000025b37e5e74c,
                0x743663c805c0890023f58c1000891ecc88a426b81d700005,
                0x50308002374af59de11e2e74c08800028752fc24467d743e]))
              (.leaf 6337 0x3ce39a9c00f2c45ae))))))

/-- Kernel-checked Algorithm 1 certificate for `6274 ≤ b ≤ 6337`. -/
theorem certChunk_098_ok : ∃ node : CertNode, verifyNode node 6274 6337 = true :=
  ⟨certChunk_098, by decide⟩

private def certChunk_099 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6338 (packHex 0 [
                0x200000,
                0x4f66a603c6e604a1d11de76313a18801485587020,
                0x124af8d9fb64f942b000018a1820003c577f4ba4495b024]))
              (.leaf 6339 (packHex 0 [
                0x20,
                0x132c86e0bed0b83f55c000e06201000d93383ba05595d91a])))
            (.node
              (.leaf 6340 0x1000dcf20b7197462a1f6)
              (.leaf 6341 (packHex 0 [
                0x3000000000000000253a7a,
                0x49992932d335adb01f2007a4230400209cae5e109d3d79f4]))))
          (.node
            (.node
              (.leaf 6342 (packHex 0 [
                0xc000000000000049dfe5419210,
                0xe62d8cee1ac11500741f0c080036cc752de6bddc81d8000b,
                0x9c404000b51c777b46e625e84083000375a6c4f93ba53ea6]))
              (.leaf 6343 0x43d09f45650c1833c))
            (.node
              (.leaf 6344 (packHex 0 [
                0x400000,
                0x2a82744901b5986bc16e5950b00b08056e6c7040,
                0x3c06554ca97d03fbd40000ca1840003828f01dfedc6148e]))
              (.leaf 6345 (packHex 0 [
                0x100000000000000db6bfb6,
                0x9480f52625f93b1042401ae9e301000343835cc177c70b5e])))))
        (.node
          (.node
            (.node
              (.leaf 6346 0xa80c6c4ef08195ff6)
              (.leaf 6347 (packHex 0 [
                0x800000000000ff,
                0x3867d381e5c2fd4691c5bca33c48684ea1a900e5fe89cebd,
                0xc45b097fa480708019ed8c0800655b3accee51fbd7780004,
                0x443040020a3b12d52b7f85e24084000454b1c46529a9195a])))
            (.node
              (.leaf 6348 (packHex 0 [
                0x40,
                0x558cbaa9feeb15e1dc0000e32203000a6d276078f88b43a6]))
              (.leaf 6349 0x100046c3fe03cc9d9d1b4)))
          (.node
            (.node
              (.leaf 6350 (packHex 0 [
                0xc00000000000000c21769169be,
                0x86b7e72b6c40b8803b068c0800447a9d61a7555313980007,
                0x644040024a8fec721b7257ec80830002c871eb6fb8d6d0e6]))
              (.leaf 6351 (packHex 0 [
                0x11cc6e,
                0x17f8871ee97e51a00b00015aa28100045d1b170395b179ec])))
            (.node
              (.leaf 6352 0x27c909c19d1fb18b2)
              (.leaf 6353 0x70e855d180e61680a)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6354 (packHex 0 [
                0x8000000000001c,
                0xdc944a78be95ec0b53a777626c30782848a0e0ec1512355e,
                0x88766d60e78053000fb30a080029782113da131a9cf00003,
                0xc30400144db8e2e6bd6ad934084000393ca8620d21c305e]))
              (.leaf 6355 (packHex 0 [
                0x80000000000001,
                0xcb13f90e1512c445a3c5f221c81f601383f0e0c2a2b998c9,
                0x7a04b16522803c00091d8a0800240afcee4e28199c100002,
                0x20304001efc9e373b36fff0c408400064afb240b36022e16])))
            (.node
              (.leaf 6356 (packHex 0 [
                0x800000000001b4a86857f248,
                0x8ef45e6f9fe08db139a1671da40100082c09a0fd533e888e]))
              (.leaf 6357 (packHex 0 [
                0x3000000000003bd0177d63be28d25eea8,
                0x9a71a424ec28a070804096d66441d9c7745a3f001a4003a,
                0x1c502000ed188e0748583dcb41030003c5ef3e295cde0a06]))))
          (.node
            (.node
              (.leaf 6358 0x606ce7f73df749556)
              (.leaf 6359 0x51ba4ca646f9d0592))
            (.node
              (.leaf 6360 (packHex 0 [
                0x1c000000000011886b76a713331aabec3364845,
                0x506df063602203000000000000002aee520f61374fd293d9,
                0x6181e300b8b21829b4edaa400d5d77660800084001574142,
                0x24e9c3657d3b96f1b00013e881000781f839353636a8f,
                0x50208001ddd1a23ef02a5a94c0870008e855e95f8d860cb8]))
              (.leaf 6361 0xdf18d485f122eba18))))
        (.node
          (.node
            (.node
              (.leaf 6362 (packHex 0 [
                0x100000000000be8c0137f86f1,
                0xa869d2c2837090b19d2238a82402000d86e487686c03afa4]))
              (.leaf 6363 (packHex 0 [
                0x533684de92c82b7dd5f3c02fc009d,
                0x505020005456ceac6017be28c1020002d58d074820111d52])))
            (.node
              (.leaf 6364 0x10002c74e560745feb1d8)
              (.leaf 6365 (packHex 0 [
                0x60,
                0x4340679077a254201c00079820500124d068e6f85933dfe]))))
          (.node
            (.node
              (.leaf 6366 (packHex 0 [
                0x3000000000019ce35b905fdb580f18ed9,
                0xf25f208319c4275188040c8dbd54a540ef7e0f4802000050,
                0xac502000ce879820e9b4c403410300029d85b3568b933d46]))
              (.leaf 6367 0x397e9d023aba1565a))
            (.node
              (.leaf 6368 (packHex 0 [
                0xe00000000000a8f8bc49d6179824c35d8d72e3544b3053b,
                0xcb101800000000000007ea52ed065ef870964316ac290278,
                0x120e41c2efb7bcfa0f043932918700a6001f25142002763,
                0xabbc99a99b9fff0001ad881000b8b16989ea2b6879100001,
                0x703080012fdc2ca60846100b4087001344314c9685c7a9aa]))
              (.leaf 6369 (packHex 0 [
                0x80000000000071dc39e2f0f8,
                0xce41b80b372a8b50f000e60e240106e72591b32e6c0a3d92])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6370 (packHex 0 [
                0x20,
                0xa4629403da0a3bdc54000bca2010033a738ed14c96be17a]))
              (.leaf 6371 0x2399bba1a31770332))
            (.node
              (.leaf 6372 (packHex 0 [
                0x800000000000fb25e8d36033cfa9c2,
                0x485687a3684db058735100c000000000000000988d8ec8cc,
                0x20ceefee514076801c508c0800481b843f77706187b80004,
                0x883040009b82e0edb1a596760084000366352efa676f9ea6]))
              (.leaf 6373 0x1001b1d61978bc3e162f4)))
          (.node
            (.node
              (.leaf 6374 0x2b4265a1429ba8c4e)
              (.leaf 6375 (packHex 0 [
                0x4000000000000000381f24cce293ad1ef446e035000bc,
                0x20502000d0147e1956df6a0a410200021df6424de761f1f2])))
            (.node
              (.leaf 6376 0x10009e230eeb00035fb76)
              (.leaf 6377 (packHex 0 [
                0x8000000000000934bef15c2f,
                0xab7b65cd549988c0a6e07d82a3810002de15da7cbac9e75a])))))
        (.node
          (.node
            (.node
              (.leaf 6378 (packHex 0 [
                0x102de8,
                0x9c9b694882ff00000c200197628100029fafead1b469a862]))
              (.leaf 6379 0x5bf96449c0622ab46))
            (.node
              (.leaf 6380 (packHex 0 [
                0xe00000000017a26,
                0x89e15b6061f73bebb9dfa5549158fb32712180000000000,
                0x16dd1d2b0d991c529b87ba58c3d845802e4b81c28000000,
                0x401c67cef5de401630b23810a00444118200881e,
                0x9278fb21aa80ce000325080c007e597a6968a6ab8e300002,
                0x50308002525655c646c616230087012b2f9a386094e09a1c]))
              (.leaf 6381 (packHex 0 [
                0x100000000000000015afc2,
                0xac34900ad16e4d301b80063c8281000509e1fac99fc384ca]))))
          (.node
            (.node
              (.leaf 6382 0x22c9508d204d76e36)
              (.leaf 6383 (packHex 0 [
                0x200000,
                0x4796c7f72724328d5742a29df18c220c237d348020,
                0x194a1c7a1e3f107c00020618200054db66c9285f1ba26])))
            (.node
              (.leaf 6384 (packHex 0 [
                0x180000000000,
                0x20f2440ef9d3844041b5e402c4a05ae0485fa1c28000000,
                0x17d45680ee789b9fc48cd6814c00630c182018e46,
                0x2e03045eb4e4c300043c080c00837e6ee082bddbcb280002,
                0xe4306001c469423985591cecc1060002f5b08bf42b7d75a2]))
              (.leaf 6385 0x26f731d90a2550166)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6386 (packHex 0 [
                0x4000000000000006796b544b079a1a4cce13a07080290,
                0x606020001777da020d46dbaac1020002416e6f77d4852e32]))
              (.leaf 6387 (packHex 0 [
                0x100ac7,
                0xa646eeb1154eda600ae00153228100029b6d9010a6a0a2e0])))
            (.node
              (.leaf 6388 0x28cfebabe6a4ab916)
              (.leaf 6389 0x100029fac0a57a565dc9e)))
          (.node
            (.node
              (.leaf 6390 (packHex 0 [
                0xc00000000001baa,
                0x65dd74e22386f470d337d23784fe85cb5f90140000000000,
                0x2d75c8178dd834937b4075410a006c768c102b0ebe04f,
                0x575b28227b80370007ee0a0c005bf91c7535123f8a300004,
                0xa03060019b15b42f8baf235041060007a3d8adef42b1ab36]))
              (.leaf 6391 (packHex 0 [
                0x100000000000000137fa2b,
                0xfbff1294e896df7038a014c7a301000c3e44fa16f4ccba10])))
            (.node
              (.leaf 6392 (packHex 0 [
                0x6000000000029c296c,
                0x22cca4a5a1bcc93842721a343c48730480a0000000000000,
                0x1b2007d065b1757c35965b615414c809d5b8e113c6559e32,
                0x25c184b40f8042000aae0a0c0042e9ab6992372fad680005,
                0xcc3060000c136982b871739a4106000449f9a5e5d0ada54a]))
              (.leaf 6393 0x6f4af9bf327f9f2d2))))
        (.node
          (.node
            (.node
              (.leaf 6394 0x24df79f741b602bd2)
              (.leaf 6395 (packHex 0 [
                0xa0000000000000a767dc21b38c68eb,
                0x65208161dc2148158878e10000000000000000e2a3205b6f,
                0x3edd6e623dc0608013fd8a0c006248bec45410dbf1e80009,
                0x444060068287d820fae0aef1410500036c8c0e981a6af072])))
            (.node
              (.leaf 6396 (packHex 0 [
                0x1400000000000257fe89a76ca10188f,
                0x4aae56622c29981f3ca8e20000000000000000d720f48e1c,
                0x76ac1e26d2c073001aec0c18003f4981349491a32eb0000b,
                0x9840c0021efb28de4d879705c10b0002acacc58e21d1baf4]))
              (.leaf 6397 0x1001221c804b8b30e8540)))
          (.node
            (.node
              (.leaf 6398 (packHex 0 [
                0x140000,
                0x5778ccc2a38a393730fa1a6f04728a670c66242020,
                0x19c6a4380a591bca6c0aac81910087b3181,
                0x800bc750e3a2870f1a4d0002e68808003ac306fe1cb6608b,
                0x1020600180ef0611fac646684085000206a844fe7d91ccb2]))
              (.leaf 6399 (packHex 0 [
                0x2400000000000a1bef4693e5,
                0x509a26f66e62c5b078a07407720400000000000000c827e,
                0x19a61a194d09eac15858057602abee387000000000000000,
                0xe72c533e59cb5cfc4114701fa007dfa3060177e26e313491,
                0x3838c600b600173428500298933a1c388a1c032000223102,
                0x800b6518e442240daa3300003206140027f7d55cbe223018,
                0x2820a000fe98837993d8f4e200890004238266dea96acece])))
            (.node
              (.leaf 6400 0)
              (.leaf 6401 (packHex 0 [
                0x100000000000000,
                0x7dbfdcb99be41456576487e16015d80ab028e18293b5197b,
                0x8c790c8112802d8005cd0a14008d9ac2ba13bc3e2cf00001,
                0x9030a000a4909927fa15aa464089000221e6acd80e5c1bd6])))))))

/-- Kernel-checked Algorithm 1 certificate for `6338 ≤ b ≤ 6401`. -/
theorem certChunk_099_ok : ∃ node : CertNode, verifyNode node 6338 6401 = true :=
  ⟨certChunk_099, by decide⟩

private def certChunk_100 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6402 (packHex 0 [
                0xa00000000001e9dc50350313418f8a,
                0x671b23945340633bb10100000000000000048ea8456b76,
                0x135a13375d40c88043de8c0c031f03e0fd083525fc580017,
                0x34406002a2a5f983d88e3f0101050003667263da8bffc90e]))
              (.leaf 6403 (packHex 0 [
                0x80000000000000e68b6d127d,
                0xdd17f25f7f85861063a03535e38100048147774a05141422])))
            (.node
              (.leaf 6404 (packHex 0 [
                0x140000000000008f82c0368ccc4ac01,
                0x70c0f9e22c29a01f4350e20000000000000001489e0d13b7,
                0x8d9e36dc94073001af00c1801790b3194edb9571638000b,
                0x9840c0098ab307187eb5a9d0410b000225446e1a0207fbce]))
              (.leaf 6405 (packHex 0 [
                0xa00000000000032a689897034f28b0,
                0x4ad51ca1dc2150158e38e10000000000000000c700e17ec0,
                0xec5ef83b0140608014018a0c005b3baa1756f8d079280009,
                0x4840600375ecfbc745dcc1ac4105002a0d97f7945d5d3820]))))
          (.node
            (.node
              (.leaf 6406 0x3b1ca9d09a925bd92)
              (.leaf 6407 (packHex 0 [
                0x10136e,
                0x5a654808263611400c20019a028100048586964541e43e9c])))
            (.node
              (.leaf 6408 (packHex 0 [
                0x6000000000024d988e,
                0xa2c32ee8299eb4a26921c34504899b080a0000000000000,
                0x31427c775c8cd8e87fd401215414d009d9f0e103b570c92a,
                0xea46757ea70042000ab18a0c00c1b1b5e139c58ecf680005,
                0xcc3060059c80e189927f77cdc1060006fc18009b82a3a558]))
              (.leaf 6409 (packHex 0 [
                0x2000000000000000c9634c,
                0x7ec059a0156dc17025800a7383020005165b9182af3f5d4e])))))
        (.node
          (.node
            (.node
              (.leaf 6410 (packHex 0 [
                0xc00000000000d8b,
                0xb653ce1b5ecd2757f7b7be37c50085cf3e10140000000000,
                0x13bde12c6e14c0bb76700bc10a806cb08c102a318c83c,
                0x11dbd7e9e900370007f10a0c000c544c0a2dcf9da6780004,
                0xa43060029e51b791a5793b3441060002551f4a2b3b70ddba]))
              (.leaf 6411 (packHex 0 [
                0x200000,
                0x1030444b0d3ea766e38d5e770e00f50095e9c7020,
                0x46cbdc97d3b832588c00010a182000d330015f407bcc880])))
            (.node
              (.leaf 6412 0x10002bc541e864a401d0a)
              (.leaf 6413 0x200028a546ed829c1f70e)))
          (.node
            (.node
              (.leaf 6414 (packHex 0 [
                0x200000,
                0x42dac2d438855edeaa4432b0aa0a7c04fd307020,
                0x116d2438b3a9fe46240000c21820004251f7d9686c00a1e]))
              (.leaf 6415 (packHex 0 [
                0x172a25,
                0x63f31ccd4f516c20144003bc228100023c075c3cd14f4764])))
            (.node
              (.leaf 6416 (packHex 0 [
                0x180000000000,
                0x1988d8d09169489b1e6b923dc4a85b2048ad01c28000000,
                0x21d763b45c73d38168ecd814d00636018200fab4,
                0x117e8ccb619ab100043f080c00a337eb5717bd4979d00002,
                0xe43060004c6a9325fe3043ff410600058c2c95a46e2a2572]))
              (.leaf 6417 (packHex 0 [
                0x30000000000123e61c645fa9ae89e4a57,
                0x28cb22235444ad9288042671f4a60e704dcb2c1802180057,
                0x4c5020003ab4281c7a6361f8410300032cbf0bbc245f7bd6]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6418 0x1000a1790a983c5749b42)
              (.leaf 6419 (packHex 0 [
                0x100000000000000441d780,
                0x89186d9758816c704b40214523010003199fea28ae71aaee])))
            (.node
              (.leaf 6420 (packHex 0 [
                0x180000000000,
                0x991e8dea225e55909942be0c3d845c02e8961c28000000,
                0x132813f260419800c244a810a00448a18200b8ca,
                0x8a22aee1a94517000327880c0029f7245ae1e40dfbe80002,
                0x503060020993d5cbc322275dc08600030d77215f0b6dc882]))
              (.leaf 6421 0x2992317754caff7999a)))
          (.node
            (.node
              (.leaf 6422 (packHex 0 [
                0x20,
                0xc294b301ae83c1cc80004f42010002e8237db9a3bf8062]))
              (.leaf 6423 (packHex 0 [
                0x800000000003b0794d19606bc217fe,
                0xc8231ba49475a0b07fb100c00000000000000c17c7ebe259,
                0xde9d365f9cc0a2002f860c0800b8a3bd7ef52ce98f900006,
                0x64304003568a0ca03cd2bc85c084001b6b0a94a2fe426828])))
            (.node
              (.leaf 6424 (packHex 0 [
                0x105a4b,
                0x6f6859f7c09625400e200212a2810002777e008163cdf2ee]))
              (.leaf 6425 (packHex 0 [
                0x400000,
                0xe14a5d01f3e7cef1fdbcaf70ca0d580773607040,
                0x41eb127aea3b814eda00000ec1840002805ba4326f9c2844])))))
        (.node
          (.node
            (.node
              (.leaf 6426 (packHex 0 [
                0x20,
                0x48c726006551fef29c000774201001b7cca4cc1258bc276]))
              (.leaf 6427 (packHex 0 [
                0x800000000000161cc66d78dd,
                0xed5c03f6fb8e88709fc074ab4381000590928d512d3c10d6])))
            (.node
              (.leaf 6428 0x10007477ebcfa0a0b5350)
              (.leaf 6429 0x100064801cd1a5a6ac2f6)))
          (.node
            (.node
              (.leaf 6430 0x370f75cb92ab218dfe)
              (.leaf 6431 (packHex 0 [
                0x122c8e,
                0x88edb99ec0c0a9a012000313a281000cc957ca39b75ceda0])))
            (.node
              (.leaf 6432 (packHex 0 [
                0xe0000000000066dde181400286f888d0f12f63584ba0549,
                0x4210180000000000000562c6b5b7891de097da86dc29027b,
                0x1234e1c2c93773e19103f5bc75e900a6001f5a142000bdf,
                0xcb17eebfa697630001af8810014e1394685ca03dd5c80001,
                0x703060000827ec60afee0d164087000d9aa94eb1f8057ee2]))
              (.leaf 6433 0x36d948b9e903c8d2a))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6434 (packHex 0 [
                0x200000,
                0x4388d63e74ebbe82bb251630d40e1c0830047020,
                0x66c12bfede30a54e40000f81820002bb71ac221922778a]))
              (.leaf 6435 (packHex 0 [
                0x800000000001a7acd49be3a49fce07,
                0xfde5cb63cc5a887216b900c0000000000000021186f683fe,
                0x34ce88504ac0850022418c0800380407464e390d9f080005,
                0x2430400e1d29ff1333cfcd4ac084000b154fb7030c4f1e9c])))
            (.node
              (.leaf 6436 0x2112a551cc91d17a4)
              (.leaf 6437 (packHex 0 [
                0x300000000000007de989cb05f,
                0xe8f75f9a4a8086706ce03d94038700042a3553349b77e3b2]))))
          (.node
            (.node
              (.leaf 6438 (packHex 0 [
                0x5836605e75dc9cd999d1c031c00a8,
                0xac50200064a4f31c9a14eadac10200022ca05248a6f6717a]))
              (.leaf 6439 0x4799900613c6a245a))
            (.node
              (.leaf 6440 (packHex 0 [
                0x1c000000000006acd6d46a8762784cc458ffdc5,
                0x586ec064a0220300000000000000353fa254a0c104abfe67,
                0x2881e600baa1182945896939e661e722b0700850015a2142,
                0xbc78c9b27899ec999000140881000577b4adb302b9847,
                0xd82080023fbfee3e7c105872c087007beaef397d3f97b2d4]))
              (.leaf 6441 0x340dec8f1736896e4))))
        (.node
          (.node
            (.node
              (.leaf 6442 0x32f85a5899081882e)
              (.leaf 6443 (packHex 0 [
                0x596e28735c7d2a36c3aa802c8008c,
                0xb85020001d5c5def9d46e1af410200025464a9be1d05c680])))
            (.node
              (.leaf 6444 (packHex 0 [
                0x209ac4,
                0x9085c4e9f6b056400f400255c28300047b143f09fc66417a]))
              (.leaf 6445 0x4000207d2c434e1fd9c04)))
          (.node
            (.node
              (.leaf 6446 (packHex 0 [
                0x20,
                0x4f67a872c29ea7c29c40011202010003362e44a2d501366e]))
              (.leaf 6447 (packHex 0 [
                0x80000000000344539ce473f40b8adc,
                0x35754e642866d08d131100c000000000000013971bae28d0,
                0x3173e77596c09280282a8c0800931e95eeffe456ba680005,
                0xb430400081a5d3d17c08857e40840003f58dc670b8489d3c])))
            (.node
              (.leaf 6448 (packHex 0 [
                0x20,
                0x1c41940cc2ca5a049c000b0020100026db5cd7ba3e69716]))
              (.leaf 6449 0x2f960c452d36a95c492)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6450 (packHex 0 [
                0x400000000000000278d7e49fc356bfd2250f205d001de,
                0x64602003c5f7b8cd354e67e44102000cc05a9488f1100972]))
              (.leaf 6451 0x76a8069a5e6a34ec76))
            (.node
              (.leaf 6452 (packHex 0 [
                0x60000000000161917560386dbfb4be7c0,
                0x44671fa2fcc3e79508080872a455ffc2e419541c01f0004d,
                0x5c506003c462b6b77e580a8f81060014275c46ecc5b80406]))
              (.leaf 6453 (packHex 0 [
                0xc000000000000000c5850e4839c65be18878602580069,
                0x2850a006ed9e627c3d428b27010800027d1a3678e5b79a76]))))
          (.node
            (.node
              (.leaf 6454 0x3fa6c422f764f5356)
              (.leaf 6455 (packHex 0 [
                0x10a578,
                0x5d3a3a8d591a72400c4001a4228100045936d3e0bf6de372])))
            (.node
              (.leaf 6456 (packHex 0 [
                0x20,
                0x23cc364b3213cb2460000790201000aed3251bb0f6b55ba]))
              (.leaf 6457 0x105c2469e1505315516))))
        (.node
          (.node
            (.node
              (.leaf 6458 0x100044961fd572db4b54a)
              (.leaf 6459 (packHex 0 [
                0x139213,
                0xb7d7dee81a4db3a01620045542810019c4a6133f8df90c6c])))
            (.node
              (.leaf 6460 (packHex 0 [
                0x3000000000002a47c32fb1035e153c1b2,
                0xd01f1be28042e7420804174c818bdbd7a3d9416401b8003f,
                0x7c5020012c46c2fb215e37084103002590a4b4e249a5f818]))
              (.leaf 6461 (packHex 0 [
                0x180000000000015a4b471878b,
                0xb9c9350e72c18930b3808dbae3830002f21e6f6ed95b8ff8]))))
          (.node
            (.node
              (.leaf 6462 (packHex 0 [
                0x800000000000121228a8d35b,
                0xdddae8be4bcb8960b82093e2e381001856055aa7fa912738]))
              (.leaf 6463 (packHex 0 [
                0x8000000000013f9749868f00,
                0x1c0bcf051a098d71318157f00401000334c91779084da972])))
            (.node
              (.leaf 6464 (packHex 0 [
                0x1000000000007a535e6fc5507980d30,
                0xf8cebb63f05f607c7a510180000000000000004bc878d035,
                0x6e38e3b45dc08a8024908c100042c2c84ef3da4718680005,
                0x5c3080016971a0b0eb5cdea7c088000255c3fe022d664008]))
              (.leaf 6465 (packHex 0 [
                0x8000000000012953ac409567,
                0x8080ebeba5658d2126e1441ec40100050f0f05f2f8cc0ad8])))))))

/-- Kernel-checked Algorithm 1 certificate for `6402 ≤ b ≤ 6465`. -/
theorem certChunk_100_ok : ∃ node : CertNode, verifyNode node 6402 6465 = true :=
  ⟨certChunk_100, by decide⟩

private def certChunk_101 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6466 0x10002d16c5bf68617fe90)
              (.leaf 6467 (packHex 0 [
                0x200000,
                0x5bc741315e75815ca3fd7e73110142c0ed6047020,
                0x1957e3b2274f2f183fc00014e1820004b74d83bd55557d76])))
            (.node
              (.leaf 6468 (packHex 0 [
                0x30000000000025796f7eaecb3227b7bcb,
                0x252f17a1fc01f989080409e0220f3d9a277bd2d4017c0031,
                0x185020005c5514d33266fa0a410300020b684d8e9599feea]))
              (.leaf 6469 0x4af06b3df41d83834)))
          (.node
            (.node
              (.leaf 6470 (packHex 0 [
                0x20,
                0xfa2469337605324dc00062a20100071a8ce5edb0052492]))
              (.leaf 6471 0x302b9a4a0d03c96a4))
            (.node
              (.leaf 6472 (packHex 0 [
                0x40,
                0x16c44bf62e4c9d18f9c000f12203000242bd90120696158c]))
              (.leaf 6473 0x2b53248ad4e78b7c6))))
        (.node
          (.node
            (.node
              (.leaf 6474 (packHex 0 [
                0x40000000000000005384a06f0869c8d7e5de6031800a7,
                0x90502000d34767239c898c674102000b90bbf0a6bf976dfe]))
              (.leaf 6475 (packHex 0 [
                0x20,
                0xf88dc031fb3a604398000cdc201000dbf9feb008a63a92a])))
            (.node
              (.leaf 6476 0x1000b3d8753edfe37ee38)
              (.leaf 6477 (packHex 0 [
                0x1800000000000a78b651ab270,
                0x232d5fefbe538b00e680d6ef44030003c017637b123948c6]))))
          (.node
            (.node
              (.leaf 6478 (packHex 0 [
                0x100000000000000226db1c,
                0x750cc044c96651b03be016c2a30100055ea0bf21bebb0e84]))
              (.leaf 6479 (packHex 0 [
                0x200000,
                0x9cc99db74414261707036732b1d02a543302f88020,
                0x18176ff55f3b8ac81400026e1820002f5f5ebf06214dd38])))
            (.node
              (.leaf 6480 (packHex 0 [
                0x200000000000104bddcb89a,
                0xfbf725700a521ec62085b089b4a203800000000000011695,
                0x3a5b366c71558144cd85605440282e8386c5b13bb8d498e6,
                0xbcdc5e01a8005dcc28500adbebda1c61b954bdc0006d7102,
                0x1fea0cf305886e3e500007f86100082315ed502d7f49c,
                0xe0208002158ee2cfe025af6f80880002ca4bf1b4f3fddf0e]))
              (.leaf 6481 (packHex 0 [
                0x1000000000004ba11967486f7,
                0xa3614e02ecd78ee15fa1b287040200043cd07ead540b9b1a]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6482 (packHex 0 [
                0x140000,
                0x5abf374625907d5b1a2a33352c7f0c070fc9b72020,
                0x2a3a858f8e7a89301c09cb81c300a491181,
                0x80a6c174da0310274ec80003598808004cb50f1e711edf78,
                0x2040010b9dbacfebb2e19fc08500040e475a6c160901de]))
              (.leaf 6483 (packHex 0 [
                0x200000,
                0x92b448605867ddf114df96231781f9c1f5b648020,
                0xb6e5dbdd5c7a10ab040001e61820003682bd060c8170206])))
            (.node
              (.leaf 6484 0x4a2817247621eb1ae)
              (.leaf 6485 (packHex 0 [
                0x30000000000003fefb07359dc,
                0xd0001c2b457d882096c069f4e38600028b1afb62105ce1f8]))))
          (.node
            (.node
              (.leaf 6486 (packHex 0 [
                0xa0000000000001,
                0x2787827ca37c7de6c70bdb21b01d48116658e11c369a405d,
                0x171a05dcf880570010d98a0c0185d0bfdcddf8121e600008,
                0x2840600199b007333d01f2aac105000f2636c4730974aa96]))
              (.leaf 6487 (packHex 0 [
                0x8000000000000087c3f56e50,
                0x9b6c737a54ca8540520026790381000d7b8ab353fa1a3876])))
            (.node
              (.leaf 6488 (packHex 0 [
                0x20,
                0xda998a884ddbaae4fc00101e20100081700659875a23b08]))
              (.leaf 6489 (packHex 0 [
                0x1000000000000001a3eaaf,
                0x806536e0fb44f430358012e1a3010015b644997e6da41308])))))
        (.node
          (.node
            (.node
              (.leaf 6490 (packHex 0 [
                0x80000000000001927373ab57,
                0xeb4bda7acb3986e0782048a32381000719d4b220e91dcc80]))
              (.leaf 6491 0x23f3a3383928e4ca4))
            (.node
              (.leaf 6492 (packHex 0 [
                0x800000000000d509213528f1519a56,
                0x78e170e318441046ebd900c0000000000000007a9646efdd,
                0xbd7a11cb1ac06b8017f90a08001915c9bd2a842230200004,
                0xc3040007b5cd6ea2cd5e6dec08400055fb73516ac2db31e]))
              (.leaf 6493 0x1000267f476ab49eec7f2)))
          (.node
            (.node
              (.leaf 6494 (packHex 0 [
                0x400000000000000027a49354548d4b07813e602cc008d,
                0x485020005c168eb9a0e42cae81020009770d64577ef88c10]))
              (.leaf 6495 (packHex 0 [
                0x200000,
                0x4c7f4e31adf6726066fc5877136180413da587020,
                0x17c933c4f49ca3d12400018418200025b1c2586fbf3eb82])))
            (.node
              (.leaf 6496 (packHex 0 [
                0x40000000000000020227e493ffd9a340a1596058401b5,
                0x686020001c7673048c0c1a7e410200035765b182bd9030da]))
              (.leaf 6497 (packHex 0 [
                0x60000000000002ba6f0b30b79a037,
                0x2c098e9e16c16f00b96e0e0801ea246945e762aeb818000f,
                0xd84040039b144188cff3bd5940830003af72ba5a4b208712])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6498 (packHex 0 [
                0x40000000000000004d17ef73bd311ff33824e03bc00e5,
                0x9c602002b94296df5041641cc1020002fd7c411f9e2eeb58]))
              (.leaf 6499 (packHex 0 [
                0x20,
                0x13a5ef9e87add2c2040006c22010002244e37ed953f33fe])))
            (.node
              (.leaf 6500 (packHex 0 [
                0x40,
                0x6df27d231b5a1cc2980009742030022d2bcf5e31aa46ad0]))
              (.leaf 6501 (packHex 0 [
                0x18000000000000474fdf72353,
                0xd62a04637409881095c068bfe38300088dc21f041df393da]))))
          (.node
            (.node
              (.leaf 6502 0x37d09b8f90c9b23d0)
              (.leaf 6503 (packHex 0 [
                0x10601d,
                0xbf0ec932f5d732800da001f382810004ccadae8b70f2a562])))
            (.node
              (.leaf 6504 (packHex 0 [
                0x157090,
                0x4fa0f45c4ddde18016e00495028100074e9151a690480204]))
              (.leaf 6505 0x2498922f940830352))))
        (.node
          (.node
            (.node
              (.leaf 6506 0x1001086935e094fa8ff80)
              (.leaf 6507 (packHex 0 [
                0x1c000000000000b519fa42cf1cfd317a2d32c44,
                0x84a8033f621c3000000000000000a4a3fb49f6c5bb53bc0,
                0x66815a0069e318284a4c71f3825fa5c533a0064000d7c142,
                0x8ca04ee21ea09abdc0000db861000066be13b49f50bdf,
                0x902080012d03e9117b35092d408700060f861cbfb083ed52])))
            (.node
              (.leaf 6508 (packHex 0 [
                0x400000,
                0x5152209ff585c45b5f0eba90be0c240660007040,
                0x18a925339de7fceee40000da184000318782c3f8b9ceb6c]))
              (.leaf 6509 0x100031ef062c6fc9fc1e6)))
          (.node
            (.node
              (.leaf 6510 (packHex 0 [
                0xc000000000000026285eb59803,
                0x2ed33ee03e40ff00652a0c08000839a8c979d8691d98000a,
                0x944040023ea05a41cf6fde39c083000284d0ed8593853d1e]))
              (.leaf 6511 (packHex 0 [
                0x1000000000000001cf5ff9,
                0xe4aa0df3353301f0406019ba83010004341a4e09d71ee88e])))
            (.node
              (.leaf 6512 (packHex 0 [
                0xa0000000000004,
                0x85c0bc2b3889275498c4d9e1e8229016f120e13bf8dda901,
                0xe94c26dcb000630015048a0c00b5a59f0fa366b535a80009,
                0xa04060059ed6318820fedd5241050003ed33e231fbd4b024]))
              (.leaf 6513 (packHex 0 [
                0x12fdf4,
                0x9aabc36caab39e0015800425428100077d6f945ffaada6b4]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6514 0x149265a35fd3284f52)
              (.leaf 6515 (packHex 0 [
                0x800000000000458ae8c745a1990e9c,
                0x93ec3763704ef05ad00100c000000000000000d837cc22af,
                0x9ae3391b5dc078001cda8c0800353f5c369f2ab80c280004,
                0x943040009bef7775ba38bc0580840003ec3054c585198b9e])))
            (.node
              (.leaf 6516 (packHex 0 [
                0x80000000000003c361303515,
                0x97e47c29e93b87d08e40603483810004d93d33243d6ec688]))
              (.leaf 6517 0x1000f328fdea761ab2992)))
          (.node
            (.node
              (.leaf 6518 0xe891da09f7233e0ee)
              (.leaf 6519 (packHex 0 [
                0x20,
                0xd6169ee8d86d4d68c00056c2010002141401d293f03cb0])))
            (.node
              (.leaf 6520 (packHex 0 [
                0x20,
                0xd00338371ac9708a40002d01810002192819e1f913cdde]))
              (.leaf 6521 0x26992fc1df40f8af0))))
        (.node
          (.node
            (.node
              (.leaf 6522 (packHex 0 [
                0x20,
                0x3493d89bdcd3b8bed4c000d782010004bd6a311153f14152]))
              (.leaf 6523 (packHex 0 [
                0x8000000000014ea57429280b,
                0x58312b28eedb8c7111411d716401000258394284e75e8546])))
            (.node
              (.leaf 6524 (packHex 0 [
                0x400000,
                0xda3897debf47734f2706752314e1ad017d4c88040,
                0x4db4212ed22eb671ac0001a8184000bcecc4c1d05892d9c]))
              (.leaf 6525 (packHex 0 [
                0xc00,
                0x13f24b94f83bd8a8f34fa2608d003bb306080,
                0x94e1631c23b69162c0000a8187000666a45c31b5826a02]))))
          (.node
            (.node
              (.leaf 6526 0x1caed737d493b0b63c)
              (.leaf 6527 (packHex 0 [
                0x200000,
                0x2af3890ff65f6b086edba8c3318e223423c6c08020,
                0x3dc9b84f120c4a7400002081820004217998640100929a])))
            (.node
              (.leaf 6528 (packHex 0 [
                0x400000,
                0x1e6695b53b8063785c8a79030e60fd409ea707040,
                0x4f9ac0b840979f2c800011218400027a1cb5b6f240304c]))
              (.leaf 6529 0x236c3fd9a54765378))))))

/-- Kernel-checked Algorithm 1 certificate for `6466 ≤ b ≤ 6529`. -/
theorem certChunk_101_ok : ∃ node : CertNode, verifyNode node 6466 6529 = true :=
  ⟨certChunk_101, by decide⟩

end Papers.arxiv_2406_06191
