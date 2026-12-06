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
# Algorithm 1 Kernel-Checked Certificate Part 08 (`1218 ≤ b ≤ 1409`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`1218 ≤ b ≤ 1409`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_019 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1218 (packHex 0 [
                0x700,
                0x85b10018d157c133380d043e71a424c4285bcc9,
                0xc00000000000001cecb139115d21e8b9b6df614813d8091,
                0x971015685498637bf351a3f5080558010698c1000b6d10af,
                0x4cce82ceb00170001d98a10002aaf6f4737437980b00001,
                0xa830800412a74ba18e602ce741070003782f3c39aa6e378a]))
              (.leaf 1219 (packHex 0 [
                0x80000000000000328276ced2,
                0x4108123577c3849044001c2ae4010002ed328e7d28f419d2])))
            (.node
              (.leaf 1220 (packHex 0 [
                0x380000000002a602b2e7e5,
                0x8a069cf5f8cf5499261d7c2c517a5060000000000000b1e2,
                0xfb377022fe64ff52c5b0dc0ee008edfc80a0000000000000,
                0x685c4c52a4514e7722eee0a4078001cc98e10023d0baa9,
                0xab5ffd6bb1801e0002e60a0c0048091c21539a3d79000002,
                0x5440600150ba001402a75bf941070006a73d943bdd93923a]))
              (.leaf 1221 (packHex 0 [
                0x18000000000001013be2fb8f871b14f,
                0xfe1bb8621426e81bec91224000000000000000502acb8589,
                0x59d56d8da0c049800cc68c1c0224295eba9b5b0220480002,
                0xec40e0002a8a23f50374fb0b408d00026b78ab693dc37808]))))
          (.node
            (.node
              (.leaf 1222 (packHex 0 [
                0x105340,
                0x6856eceac06c5a000d4001dc430100083cd300d6260a6d38]))
              (.leaf 1223 (packHex 0 [
                0xc00000000001f70851cd4e497bc18ac8637863c45,
                0x9706fd95141400000000000006729e785cf59c32fb05637c,
                0x27825901099120200e0ac5d46e625c43761007e0013b4181,
                0x8005988aea58ae10773a0000bb080c0042f2eb660f699d63,
                0x402060008d037705cf322d6cc08600077dbc89993eb827c6])))
            (.node
              (.leaf 1224 (packHex 0 [
                0xb0000000000121d,
                0x2bcb18cc0c283aea5a6fa31dc2bf43651bca140000000000,
                0x375eee659693ece60254d32620825901a5cb1224000000,
                0x234ea2563f14fff473e86cc23020200ccb4204000,
                0x65d9e52882bf3409d85e182601b600635838,
                0x70398911b8693e80da44a00bc00181a306003f16dbef26cd,
                0x1536e200500005d82860076c6b6c595dc6264860000b5103,
                0xbcfd3949a3b4f76840000160618002f7596c03dc363a0,
                0xb820c001d865e6f0f7f655cd808b0007b0b3b1c6577f486e]))
              (.leaf 1225 0))))
        (.node
          (.node
            (.node
              (.leaf 1226 (packHex 0 [
                0xa00000000000048a32,
                0x5c0ad08098b26ed66db10412cc0d32089100000000000000,
                0x37fddf75bfd14295aab7e09806d8018db0e18020026421,
                0xd6b1ac947f00140001768a14000233cbe88cdc9768400000,
                0xb030c00244a10b172c4f5d24408b000504e7b873b077cc8a]))
              (.leaf 1227 (packHex 0 [
                0x6000000000004c539d,
                0xb615e79711aab6aedef1e22ccc3813a8a0a0000000000000,
                0x236b8198a407eea2b03f41e13c12d00851290125e4a4a730,
                0xf3f49e28e003f0009de0c0c024bb9513e91f89c75f80005,
                0xd840601c8b1c0c7ecb3c89c401060003805fa772195417f6])))
            (.node
              (.leaf 1228 (packHex 0 [
                0x1000000000000001751a91db6,
                0x6f1debec661e84403d001786240200023b0362b5488470c4]))
              (.leaf 1229 (packHex 0 [
                0xc00000,
                0x358c0f185e434a1bfc6aae4f10a13840e09c89100,
                0x122fdc74abbf6f8a25c00017620d0004637f8368a5eb2d2c]))))
          (.node
            (.node
              (.leaf 1230 (packHex 0 [
                0x38000000000290c62f7731,
                0x1b458c70755051e9271da02cae7a5060000000000000c991,
                0xda89d721e13284bf29d0dc0ef008fd9480a0000000000000,
                0x61ffe534dbe527f44e8ca0a4078801cf18e100418debd6,
                0xf4d501b6ae801e0002e90a1001486cfa37281ec551000002,
                0x58406000177ebb9f2f2918e0410700065c0e2150d80a6cc6]))
              (.leaf 1231 0xcb00fc515143774f6))
            (.node
              (.leaf 1232 (packHex 0 [
                0x700,
                0x7905f934f861e9628ba7ae7671a6250828d28c9,
                0xc00000000000007c2a3fc27a078542ac0be5214813f8092,
                0xfb9015d782592ae861d0181f280560010898c10008f973af,
                0xeff51a50a980170001dc0a100171d7bf35df031e4e000001,
                0xac308002a503a2e0cddb9138410700076f597f397600cda0]))
              (.leaf 1233 (packHex 0 [
                0x14e55e,
                0x20bb16f213fa5d6014e003f18301000f8dda8b0ab883578a]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1234 (packHex 0 [
                0x80000000000000018c49773f,
                0x81c4f07d92bf82a01fa007dc63810004993f05d4e4376788]))
              (.leaf 1235 (packHex 0 [
                0xe000000000001475c443c2fc45a3e2a1da27624c2d00239,
                0xbb121800000000000001876ae8974b05bb04957e1c1e81a1,
                0x90561c2a63b7f2a6cb9c22fe14b00780012481820020b0,
                0xc0c01edf56e78800012808100080a31b221cfbe783580001,
                0x2c30800061ecc1fecaa1567841070004dabfae0a174e4580])))
            (.node
              (.leaf 1236 (packHex 0 [
                0x10004c,
                0xe6c19a562b08e6a005000060428100034249219a999ba37a]))
              (.leaf 1237 0x3000436ea835b85bfd6a0)))
          (.node
            (.node
              (.leaf 1238 (packHex 0 [
                0x30000000000007c6f20b10446d9007400,
                0x3a8312015bc10cf6c90401dfd85b906f181c441c01380023,
                0x58502000f88bab54a687c4af41030003e66d3f032716108e]))
              (.leaf 1239 (packHex 0 [
                0x800,
                0x9128be429b4e937b1db6fc6971e82d7c3984c8a,
                0xe000000000000215ca32e7c41a4fd866bbdb61a41c28104,
                0xae90180000000000000028d6854ba0738595998b0c168116,
                0x49d71c297884a1d8a453ea7bb400056000a75182000467,
                0x4363b1910a3f7e0000bd8810004860e71b24e2da39c80000,
                0xd4308004a0b510262e79a8d2c088001727ca454bc54cc764])))
            (.node
              (.leaf 1240 (packHex 0 [
                0x30000000000002cd7ec9da4377ec1c49f,
                0x55ed11814f40fcde0904028bbfab8a9c1ef52a7c01300021,
                0xe850200038bda8bb9f0c1ede010300085df01021b282c0ee]))
              (.leaf 1241 (packHex 0 [
                0x1000000000000000d568078a5,
                0x1d58fa8ce1e833029a00c68038200099c4a606bba9ebac2])))))
        (.node
          (.node
            (.node
              (.leaf 1242 (packHex 0 [
                0x3000000000000089731a6750dd71fde2b,
                0x96090ce0da407ba808040067ad7c939d3c45129400e40015,
                0xc502000cc612073031569b801030002716d2945beedc820]))
              (.leaf 1243 (packHex 0 [
                0x3000000000000005e8d779eda4cb266cc,
                0x82ad08c08080333008040009e42648096ff3a8dc00a0000b,
                0xb0504000bc591c125217d53381030004dee2e7a6e9c19418])))
            (.node
              (.leaf 1244 (packHex 0 [
                0x1000000000000000386138824,
                0x31cb3c6c38bb82a01f6007c703820004e99cd438853fbdfe]))
              (.leaf 1245 (packHex 0 [
                0xc7ef35633e6bb12885fc002d80091506080,
                0xb4959c419f231d44000004a188000908e36670157989ea]))))
          (.node
            (.node
              (.leaf 1246 (packHex 0 [
                0x8000000000000000dc4948c1,
                0x9a618993e81082901de00727238100092af49a3b58563d74]))
              (.leaf 1247 (packHex 0 [
                0x30000000000003e930e4231856b2615aa,
                0xff19124161c11495490427bfb15d4c6d1428b96001380023,
                0xfc50200098d6cf932a33d09e410300029f62a65e4da05356])))
            (.node
              (.leaf 1248 (packHex 0 [
                0xa00000000002dfc5b1,
                0x909593cd84b32aaf7fb1d42b043468aca100000000000000,
                0xec45e9c595bdea887cfd460f80d5004ae18e18049083202,
                0x21f0869c5f00210003578a1801870441fd98278976a80001,
                0x3030a0015571287521287233408a0002e781bdda8373432e]))
              (.leaf 1249 0x25d1f2ed82c6e8926))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1250 (packHex 0 [
                0x200295,
                0xc902bd6fa6ca63200600008002830004bd713eeea88ce99a]))
              (.leaf 1251 (packHex 0 [
                0x200000,
                0x8150b60b8047688f1cf6db082073802af207020,
                0x12222649e364b55e4c0000a2182000275477ef2c28dd5c2])))
            (.node
              (.leaf 1252 (packHex 0 [
                0x100000000000000abfe7e7a28,
                0x215a1a3c0c4e84b046601dcde402000587524c7903e4be48]))
              (.leaf 1253 (packHex 0 [
                0x9000000000013bbf7a12177cfa26df499,
                0x365d1d22a943388fca0c77062e5b28276b2902cc01e8004a,
                0x8860a0033483d0842f59e4eb410900077f0cfd5b26dab7c0]))))
          (.node
            (.node
              (.leaf 1254 (packHex 0 [
                0x30000000000000089067b0bce7de84c86,
                0xa2f30c20c9006bc5c8040095dfd12180de15a92000d80013,
                0x3050200069b30746540b01a44103000994a2429703968276]))
              (.leaf 1255 (packHex 0 [
                0x115f1c,
                0xe1cc8fbcd723980118002f243010002026fa538a8921674])))
            (.node
              (.leaf 1256 (packHex 0 [
                0x600000000000006d0e4ee056cdba69054,
                0x1ed10c80d2c074b10808017ba80b101fa6eea70c00dc0014,
                0x3c50800154ed597cc7b6bddf41070032fb05ba3e213e6baa]))
              (.leaf 1257 (packHex 0 [
                0x60000000000000046111d96469c4f,
                0xdf9e71960e00bb003c488e08000b60fd39a770e8fb500008,
                0x3440400025f70eba30c5bfacc103000224c7223685b79476])))))
        (.node
          (.node
            (.node
              (.leaf 1258 (packHex 0 [
                0x40,
                0x4258cd5e088baf2cc0004742030003e58c7c3e76fd55ce]))
              (.leaf 1259 (packHex 0 [
                0x1000000000000000113926,
                0x1290cd2855c0773016a00481030101dbfe36317498297074])))
            (.node
              (.leaf 1260 (packHex 0 [
                0x1200000000000805d09da4657a7,
                0x1e4175896962bc3940352b0922000000000000019c5403cc,
                0x905f7cfa36392242b02a801461f203800000000000000331,
                0x846175bc5bc3523c2f82a01f8007d043860a582783570985,
                0x33fba200ba0017f6305000729914cf17e2a5ba400024b102,
                0x8028477109f7b76651a3000038061400537796911ecaeb06,
                0xa820a00188435c7369025c3b408900025509fbaf07708002]))
              (.leaf 1261 0x40004fae426dead81c9a4)))
          (.node
            (.node
              (.leaf 1262 (packHex 0 [
                0x1000b4,
                0xf70c3c6ae6f3ff400500005ea2810005a9ce5a052e5b30f4]))
              (.leaf 1263 (packHex 0 [
                0x300000000000000328f5b4472d41d4109,
                0xfd59082072802a440704003d61be170fab242e140094000a,
                0x44504001266498a231687e2881030003f01a6fed98f729e8])))
            (.node
              (.leaf 1264 (packHex 0 [
                0x80000000000000,
                0x5b780d90da6c64e709fe79618c19b00e00d100c27925b283,
                0x664945b1b5803600079a0c0800117afb5654849e1de00002,
                0x103040001ab8284a14b945b0c0840005b8549b6f90e0f8da]))
              (.leaf 1265 (packHex 0 [
                0x3000000000000007ec89b7194330793cf,
                0xdb709808f803d77c80400382e421e93532157bc00ac000d,
                0x305040007ef5735878f59c97c1030002c4ad3897174dbc60]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1266 (packHex 0 [
                0x200000,
                0xb731f7f48d6eadd244a64230e20f9c09af6c8020,
                0x11ed3f22e919937e1c000136202000f6322d889a521ce72]))
              (.leaf 1267 (packHex 0 [
                0x200000,
                0x1042042e903d635989f4526b0ee10a40ac56c8020,
                0xe7e61c59313968d240001462020003070ce0db108df184])))
            (.node
              (.leaf 1268 (packHex 0 [
                0x2003a8,
                0xe4f57025f7f755a006a00096828300090bfa1894c681935a]))
              (.leaf 1269 (packHex 0 [
                0x300000000004d35ef351fce7f78502365,
                0x3d471fe30503f9c60a046786eec98bcf05e0764402100055,
                0xb46020026c85a0555c16c8b44103001c8ea3de6e81bc1cd0]))))
          (.node
            (.node
              (.leaf 1270 (packHex 0 [
                0x1004e5,
                0x2690313dfe0237c007e000c7c2810011bc51900230e0a9b2]))
              (.leaf 1271 (packHex 0 [
                0x80000000000042,
                0xfcfebfdf55299916ab52d1a2a43690310fd120ee7b2fe7bc,
                0xae87bd3e51805e8013768c08002fe52a34cad69ff3900003,
                0xdc404000abb6949a75817d74c0840002c8dc5775e57099a2])))
            (.node
              (.leaf 1272 (packHex 0 [
                0x90000000000132084ebfc5ac058acc,
                0x1f4f7bb2523bd85adad8a10000000000000acd7386d7d09e,
                0x92dcb456a6622828e81e611121c000000000000033c7776a,
                0xc29cad6c9e4c05c2001bf00a2861c35d93adc744a1198f1e,
                0x990099001b2c18280182392aa281362611c003400048a142,
                0x8018ae233b26ab795593000061081401d7ba03e1abb9c328,
                0xd020a00141a4bffe2e043052408900802bb30931b6c9538c]))
              (.leaf 1273 (packHex 0 [
                0x800000000000019f3ba1a9f7,
                0x59ca8fbf6e5586006380351724010043914022e879ae0a2a])))))
        (.node
          (.node
            (.node
              (.leaf 1274 (packHex 0 [
                0x200000,
                0x267485ecf73b42c54cb63b0760640021ac87020,
                0x112b3531f5f4a914bc000090182001320aaac62edf4e566]))
              (.leaf 1275 (packHex 0 [
                0x5000000000007897c3,
                0x7656bf0ca71e81b0f931ae26342b00749080000000000000,
                0x3adbb1ed2142fbe0f9c89a0e40c1803fe00e0c06180ba91,
                0x184dc33547801e8002f70a0800523a13d1594d1952f00001,
                0x18304000287c3c74ef36ab2bc0850006f0e1bdeb6a4d336a])))
            (.node
              (.leaf 1276 (packHex 0 [
                0x1000000000000000180790413,
                0x229c094523a382701c20067923820003012b777f14cf0f52]))
              (.leaf 1277 0x50002881c4a219feda20a)))
          (.node
            (.node
              (.leaf 1278 (packHex 0 [
                0x800,
                0xa99e161d248a87e7e1185bda3180208820e4589,
                0xe0000000000000422d2b11edc308947e43e4615414f809f,
                0xc11018000000000000000c031c8cb29256efbc15ac1300d8,
                0x307e1c2815680cb648b5c25de69004500075c1420009ed,
                0x3ca7aad22ac95900008e88140285eef465ec5dd92b500000,
                0xac3080034fc4db4700aee7b940880004cb067e39d84407fa]))
              (.leaf 1279 0x27147ad8e3e6882f4))
            (.node
              (.leaf 1280 (packHex 0 [
                0x800000000001c07430e4cf5348f5af034,
                0x5aa91b827502d1c8490c0000000000000002b23a830765c7,
                0xcf4c621a0a807c801eba0e100021f4affa53339ba2d80005,
                0x384080011eec24429140ed3b40880002669e2a8bfc19f0fa]))
              (.leaf 1281 (packHex 0 [
                0x200000,
                0x2aea50fa43459d2baa998e30fe12400c90cc9020,
                0x17f2f8145347246ad400016020200027d02455af3299c92])))))))

/-- Kernel-checked Algorithm 1 certificate for `1218 ≤ b ≤ 1281`. -/
theorem certChunk_019_ok : ∃ node : CertNode, verifyNode node 1218 1281 = true :=
  ⟨certChunk_019, by decide⟩

private def certChunk_020 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1282 (packHex 0 [
                0x200000,
                0x1aff51ed6e6f13146c8063d1118220c4214cf49020,
                0xef15c3709e4c5020000023e202004e4214d4bf436bcf9e]))
              (.leaf 1283 (packHex 0 [
                0x102375,
                0x8c4a41749f4e5a2009e00125028100020c9750abe50916e0])))
            (.node
              (.leaf 1284 (packHex 0 [
                0x800,
                0x1fcbc46cc26eb4a3ee931755432643e70618194a,
                0xe00000000000083067efc986ffda416c45d1e200252019d,
                0x63921800000000000000f4e5b4debe5a973e2c08641b0161,
                0x6d891c285900a2ebc19396f824f0069000e83182001e28,
                0x169f47e5790aab0000f608100246ce22458e9c8334280001,
                0x4308000418fb2158692fa480088002f1592e2a814025ce0]))
              (.leaf 1285 0x400026f741ff90af034ee)))
          (.node
            (.node
              (.leaf 1286 (packHex 0 [
                0x20,
                0x366c9d6b62d574c14000462201000232b2ad410e0273e8]))
              (.leaf 1287 (packHex 0 [
                0x700,
                0x19fad8682cae60e312ac8e0171581bd019561c9,
                0xc00000000000000eccabffdb9596b2b76a7fa1140f98061,
                0x8e9014d44ac4678adc799a82f8046000bbd0c100028fe190,
                0xd36c7e901680138001698a100077e4d30f93ba05db500001,
                0x5c308006f394e93b81d8eb4a41070002bb21d2e9d3783c5c])))
            (.node
              (.leaf 1288 (packHex 0 [
                0x700,
                0x53ac6d1ddf3c4f3cce768539518220d02160509,
                0xc00000000000002e27971b381b35efb1f526213011f807b,
                0x8c9015d276b47738b187edae4804e800e4a8c10005bd90c6,
                0x9430a6098d00158001a70a1000886f121b67bd50f8d00001,
                0x8430800063a12963b7856c53410700027b46c06e5d4b87e6]))
              (.leaf 1289 0x10015d82dc8b588559218))))
        (.node
          (.node
            (.node
              (.leaf 1290 (packHex 0 [
                0x380000000000827c112f8e,
                0x9328fa1d24dba23902189020b44850600000000000008a29,
                0x7e5cec3c49da81458d0c40cb406df6c80a0000000000000,
                0x1ac616735b4552115a13ae09406900171b8e100168c9d9d,
                0x94036dec2f801b00026d8a0c000569450d24bdbe42f80002,
                0x83080037986e9a929ce3e8bc1070002ee4499629785bab8]))
              (.leaf 1291 0x8d8be33052918d004))
            (.node
              (.leaf 1292 (packHex 0 [
                0xc00000000000040792,
                0x5f0794d6928de4196bf11614b00f7bd09140000000000000,
                0x3cc123d08fbbd5d2235fee0c809e002d778e200892105f2,
                0x12a61b0631802580042c0a1c006adbcc9f3fb80ec4e80003,
                0x10410049229f0a81dd4e52b8c10d0034f8d1796afd189390]))
              (.leaf 1293 (packHex 0 [
                0x60000000000002c27a,
                0x76e7fe02698ba7d0b7f1641d3c1b8b5490a0000000000000,
                0x14b00f0ec73001d3caa22160f40d280497a8e1029cc74918,
                0xdeead511c4802f0006200c0c00140902daab4f6b03b80004,
                0x14406004e3bc671e7966d429010600039511c6ab26c32df8]))))
          (.node
            (.node
              (.leaf 1294 (packHex 0 [
                0xc0000000000257b3d96caeb9bfb615c5487663f05,
                0xf307c077141400000000000009eff0e514fce276b1c1a144,
                0x2902780121012020e43c316a9c76ed2cf5d008300150b181,
                0x80720467babd537249e80000c4080c004369693732e09f83,
                0x7020600037e2d895276680d28086000f855575e8180c0dda]))
              (.leaf 1295 (packHex 0 [
                0xb00000000001ee6040fe9150f8d96d9abd6df1f02e803ba,
                0xb50a14000000000000a4f4fad301fed25cb64e6aea218278,
                0x81cb011224000000000000046b6156b665cc8685907ebc24,
                0x821a00dcae204431662f62e6887564fb502701c8006a1838,
                0x7083af46d34b7b19ec55600c200198030600102877e53f95,
                0x7cb2120052000620286000d8becef82115e9f7c0000bc103,
                0x5307481fdd1c3c32f00001686180a82146c4e1ed5ff65,
                0x3820c000ffddf833eb12593c808b0006f467533f098ea75a])))
            (.node
              (.leaf 1296 0)
              (.leaf 1297 (packHex 0 [
                0xa0000000000003fbe2,
                0x1a71f115a61337c10f110c13c80e5bd09100000000000000,
                0xec4ec1673183d7baf16b609c072001a8b8e1801beb1ea6,
                0x778b365f9880148001888a1802115c8455ddf957d4c80000,
                0xb430c007f82cad724f748c5b008b000287c2871811fef850]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1298 (packHex 0 [
                0x6000000000023db998,
                0x4bf02259a546c2ca3111f82fa83e2c9ca0a0000000000000,
                0x33f6cfad7cddb888b55a77614813c8090cc90104789ad0aa,
                0xa7b03e3b248041800a898c0c016593077b8711354b000006,
                0x2040600823a6be29f06c4411810600024eac537c8752aec6]))
              (.leaf 1299 (packHex 0 [
                0x600000000000155262,
                0x70f1970318256c9eba31641d501ba69890a0000000000000,
                0x14b95451ba765cb8937c560f40d30049b48e102504e57f9,
                0xd028770d88802f8006238c0c006b0ff09116ceee1b280004,
                0x1440600a55a331ac006c13578106001629ebb4f3504f13fe])))
            (.node
              (.leaf 1300 (packHex 0 [
                0xc0000000000001f069,
                0x6e4fde831a21b3107b311614c00f90449140000000000000,
                0x2f68082f19d9e66425e060c809e002da78e201ff02de3d,
                0x2fd0295bcd802580042f0a1c00a73a321fdfd94efff80003,
                0x1040e006b8ac5cdab50c0d6c010d00059249fffe3e60deac]))
              (.leaf 1301 (packHex 0 [
                0x2002db,
                0x280246f97a45f8c00560006c8283000628103f4b18ae14c2]))))
          (.node
            (.node
              (.leaf 1302 (packHex 0 [
                0x380000000000d529e60d6f,
                0x2b05db8ded03bf90318b421022a5060000000000004bd4a,
                0xdb80df358dd36e3cd770c40cc406ed0c80a0000000000000,
                0x255ae9491c24c03260af20940698017408e1001e5af191,
                0x308ef6e11f001b0002700a100076c1bd82141b0522f00002,
                0xc308001feb2f823be6a1513c107000ccf7968354a15a64e]))
              (.leaf 1303 0x3726ea6b62ee3274e))
            (.node
              (.leaf 1304 (packHex 0 [
                0x700,
                0x6a4c988afd44960064fdb4385184211021ca749,
                0xc00000000000001c8e192117d902bd3931e0e134121807c,
                0xd39016a0dcc4a299f1a48b279804f000e690c1000a89c9f7,
                0xb95a348f1980158001a98a1000280f5d67063a19a4e80001,
                0x883080032af641f6c6cbfc16c1070003263100edc02efc0e]))
              (.leaf 1305 (packHex 0 [
                0x700,
                0x22d4c74f89a7ee4e1de1ba36915a1c0c19b0d49,
                0xc000000000000014138c14c17ec446fe5ef061140fb8062,
                0xb11014e6ab034542be4e4cfd58046800bd90c100021c3611,
                0x298d463aa1001380016c0a1000b91b93abda032d9c280001,
                0x5c30800199e965a2e563df04c10700020f87c0cf5001492e])))))
        (.node
          (.node
            (.node
              (.leaf 1306 0x100028c7e857f5ca5391e)
              (.leaf 1307 (packHex 0 [
                0x200000,
                0x5d0b8c176d8aede34038270aa0a6c04f06c8020,
                0x7416d08895c0f91140000dc1820004b8c56641515a6de2])))
            (.node
              (.leaf 1308 (packHex 0 [
                0xe000000000000cf10482b9102e5c6fc57568a20425881a5,
                0x1d9218000000000000005c4c8e318a632d2c06894c1b0164,
                0x6f3e1c287d8f2960a46d7c3f17b0069000eb1182000946,
                0x2383c35f41a3690000f80810001acbfe3ac727d8e1e00001,
                0x4308002fae0372757328c9bc0870002321f9ab947491b94]))
              (.leaf 1309 (packHex 0 [
                0x18000000000000004bdad5206,
                0xa5d9ab3b606982c0218008a50384000cf1ecdb506ae7d492]))))
          (.node
            (.node
              (.leaf 1310 (packHex 0 [
                0x200000,
                0x677e86e8d6b50348f8b36509608b403a9c88020,
                0xf7e1f80a7264b1529c0000be182000356d62899a7c2310a]))
              (.leaf 1311 (packHex 0 [
                0x3000000000000056b15b007d932029235,
                0x15ef094089403936880400198947d45e61243e6c00a4000c,
                0x8c50400802a60614a592f924c1030004ca672b6cefc565ca])))
            (.node
              (.leaf 1312 (packHex 0 [
                0x800000000001f2493e79efd561eb0c9a6,
                0x18ed1be28002e6e0890c0000000000000019762e1c1ec2a6,
                0x7e1d60be0a807e001f5d8e14043aab6168035ae3e0c80005,
                0x4c40800283dcf490ff96a9e280880002cb931353dda9f4e4]))
              (.leaf 1313 (packHex 0 [
                0x6000000000000132feaa1f7f56e1ba64a,
                0x6eaf10a137c0dff709081af6f07d5895fbb2e5dc0120001f,
                0x2c5080078b1e70c0a989fb6ec10600024cb5d5290bcdae6a])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1314 (packHex 0 [
                0x800,
                0x38353ba59637cc8e46770fc17186212821f9b49,
                0xe000000000000038ef2a329b71fa095228a8e15815580a4,
                0x4110180000000000000007b1d5686e437c2f0a2d4c1300db,
                0x31a11c280d2b014d472aa3b959d004600077f142001807,
                0x5b64eba729b47500009088100098131062bf8f8dfce80000,
                0xac3080012584e7548eba4132c08800034c0294d185850e26]))
              (.leaf 1315 (packHex 0 [
                0x200000,
                0x10f67d44d0d65556de5ab9bf10613140d84389020,
                0x269692166fad39fb400016c2020007b598dd6729efeb82])))
            (.node
              (.leaf 1316 (packHex 0 [
                0x3000000000001088e74a1ef8cd45874d8,
                0x24eb1b226a02bd0b890404f36a4caa4c32b8c6b401c80042,
                0xb4602000a72ef893632c85c6410300028cb41d6936e90e44]))
              (.leaf 1317 (packHex 0 [
                0x180000000000000654f32efff,
                0x490782ad929184d048401f1c0403000dd050aad9dc17761c]))))
          (.node
            (.node
              (.leaf 1318 0x13a334a1c6173d9efa)
              (.leaf 1319 (packHex 0 [
                0x200000,
                0xc67fa6a39116fbfdb4905c0111e159c10a37c9020,
                0x435a40c9ffabbfac40001942020003a45f811edb7f57f6])))
            (.node
              (.leaf 1320 (packHex 0 [
                0x10000000000000d242b655ac00d,
                0xf9a6ad6cfbe2302a001fb88121c0000000000000228fe785,
                0x9e086c6d65910bc2081c900a8a81c35d15f38e087c55ba4a,
                0xc2009b001c06182802e2d43a0b9202196ac00350004a8142,
                0x800d9a9e4ac36387b2ab00006308140076430116b8f96773,
                0x3820a004b679461a88314c96808800028c67161d4c32419e]))
              (.leaf 1321 0x26ded82bedcf9fb48))))
        (.node
          (.node
            (.node
              (.leaf 1322 (packHex 0 [
                0x400000,
                0x18799b9ccf43eff1a8c6ec2b51401934157ea09040,
                0x2a663572ce1d95bc1c0001cc20400041d9e205f4bd5f392]))
              (.leaf 1323 (packHex 0 [
                0x3000000000012d3836188d26a972b2c59,
                0x400920a31f4433ebca044023b45413249c7530dc021c0058,
                0xbc602002a04e8b772a351c5141030004c3a3810c9f98330a])))
            (.node
              (.leaf 1324 0x10005e3a868cf91bae626)
              (.leaf 1325 (packHex 0 [
                0x800000000000df7142044066de0dae0bc,
                0x11111f82fac3e334ca0c0000000000000010f546087a28c4,
                0x68968a160b809000270a8e1000ee1a4fd9b13febd1480006,
                0x204080001d5b04b42067ca7c80880002cabad976a50cf57e]))))
          (.node
            (.node
              (.leaf 1326 (packHex 0 [
                0x500000000000067a44,
                0xaa1f32db6fdc916aac910a13640de74c9080000000000000,
                0x30dceff5eea21a6f9cf1a09c0708019d98e0c004a5ca92,
                0x7e7e2c753900140001808a0c0114bb74ac527b9cfa980000,
                0xb030600191fb4fb6692158cc008500050b2f1147c7c42c6a]))
              (.leaf 1327 (packHex 0 [
                0x400000000000422645f5cf1a8fa4070f4,
                0xbd431f42ef43ca808a06000000000000000bcc2c0860d9d9,
                0x6834a7f60b808e80264f8e080090667123cdc86e57b80006,
                0xc40400163b6f651e0ab97fa4084000243c544a32731e7ee])))
            (.node
              (.leaf 1328 (packHex 0 [
                0x80000000000001,
                0x15722db2db38f1643b113b21941a980ed57900c3c43523ba,
                0x8980470dd700370007eb8c080074588b5942152fa3b80002,
                0x1c3040002ea1da2f689985854084000298e8c717ffbbd618]))
              (.leaf 1329 (packHex 0 [
                0x8000000000000319cb6b0c0e,
                0x69d6305648e1875081c0528cc4010003ecfa002762162472]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1330 (packHex 0 [
                0x3000000000000aaa03806d04c41037c9b,
                0xe4391481a3416f18c904045f644a043696b5d9600160002b,
                0x50602001a50b8e13a576eea84103003842940803e4673d78]))
              (.leaf 1331 (packHex 0 [
                0x11f7b5,
                0xbe43ffa76b63f4601600044c830101486876b915863d3568])))
            (.node
              (.leaf 1332 (packHex 0 [
                0x120000000000026a8702f104419,
                0xb4d6f320d322d43bd83941b92200000000000001fbcdbd0d,
                0xcbd4aabfd71c4b42c02c3015bf6203800000000000000311,
                0x47aaf9ceb8e959169882b020800842a38609d6a927ded922,
                0x3db0a800c0001918305003e9e14a4e468587632000262102,
                0x80232e0f943c496c4e6900003986140116ba05676e6044a1,
                0x820a0015bb28594674e0f8780890002235073a6e7c2fdb6]))
              (.leaf 1333 (packHex 0 [
                0x180000000000000017564a051,
                0xc38cc576dca182701c000668838400023c0431ee2d8e055e]))))
          (.node
            (.node
              (.leaf 1334 (packHex 0 [
                0x200000,
                0x21b2e08f9a5f206e8b08debcf1781fa41f6a289020,
                0x10df804bfdefbd977400022c20200068092deda4172722e]))
              (.leaf 1335 (packHex 0 [
                0x400000000001b49bdc2b87cbdd8918396,
                0xb30d1942308253abc9060000000000000003406a03c4d0a2,
                0xbabd5cc209c072001a8f0e08006897e46b7e561796080004,
                0xbc4040005bdbe45c2273b567c084000202572a9216a421e2])))
            (.node
              (.leaf 1336 (packHex 0 [
                0x12c049,
                0x60bff2daf1a257a0142003b42301000ca03dddb3eae0d5b6]))
              (.leaf 1337 (packHex 0 [
                0x200000,
                0x64ac89590eb6bb49b57d5dc712816a411fb2c9020,
                0x178843ec79fafebbe40001a42020004aae9f190be5c7990])))))
        (.node
          (.node
            (.node
              (.leaf 1338 (packHex 0 [
                0x2fd60139a3e2747cfc9e205403f000f9f87020,
                0x46434cdf336e7e6a08000062182000215c8611b78a109be]))
              (.leaf 1339 (packHex 0 [
                0x30000000000000046cb827353a33d64bd,
                0xae73084075802c2c87040028b84b1238f23f09440094000a,
                0x8c5040017c1eca137f16ba2e01030012917424860d32eac6])))
            (.node
              (.leaf 1340 (packHex 0 [
                0x60000000000001832bcd0846c04de9243,
                0x94dd10612fc0d6984908031037523015cd8b41d4011c001e,
                0x445060000838fe00d1840f2ac10600254c7e0ca30d748462]))
              (.leaf 1341 0x20006ed38ad560f782d74)))
          (.node
            (.node
              (.leaf 1342 (packHex 0 [
                0x60000000000059d702,
                0x5ea13261a5d27ad07591b426f02c649090a0000000000000,
                0x1b2d0c2a0ab55cac91b7c5612010b006d421010aae18af74,
                0xb1a584111000390008670c0c00a88fb19bb137f4a5800005,
                0x284060022c78e67a59f5bbe14106000225c713c365764992]))
              (.leaf 1343 (packHex 0 [
                0x300000000000006f00efd42eb0ba1efaf,
                0x19830c60d000721c880400c48619a86e40821ddc00dc0013,
                0xdc504004a3d94be11ce14419010300064f08cf390b5c27fa])))
            (.node
              (.leaf 1344 (packHex 0 [
                0xa0000000000238e018,
                0x7d9a278ff3a895372471ec2dfc3a91d4a100000000000000,
                0xcc86cd8d93bc599f6827ce1000e08051a48e180582fa986,
                0xedde07a1be802200038e0a18005f76cc156d5db33b380001,
                0x3c30a0025fdbdbf431618088c08a0002653fa3fe1692f466]))
              (.leaf 1345 (packHex 0 [
                0x50000000000067071d,
                0xfb9e5846d45a3fb2f731a424cc2866289080000000000000,
                0x2c17adfbec01e8f02c3d4e0e00bb803ca78e0c02abd0d44,
                0xb10425509f001d8002d88a08008d2931fc5b710201d00001,
                0x1030400098322aad01f072a08085000200b462efc587ddee])))))))

/-- Kernel-checked Algorithm 1 certificate for `1282 ≤ b ≤ 1345`. -/
theorem certChunk_020_ok : ∃ node : CertNode, verifyNode node 1282 1345 = true :=
  ⟨certChunk_020, by decide⟩

private def certChunk_021 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1346 (packHex 0 [
                0x200000,
                0x467c8f43a0d00a5e3a2a3ab0c60cf8071c108020,
                0x13af036780ca4ba71c000108182000b6d5a79cbdfff8ad2]))
              (.leaf 1347 (packHex 0 [
                0x4281446c3210c33c141800294007b,
                0xd8602001bccb59c5481343ccc1020003b6a05aaf3d367dc6])))
            (.node
              (.leaf 1348 (packHex 0 [
                0x1000000000000a5e513591efe,
                0xbede4cf043ab8880a0a075d4a4820004d91e8a80705514a2]))
              (.leaf 1349 (packHex 0 [
                0x30531b,
                0x1c818fc94576f9800a00012c628400020922902072a2223e]))))
          (.node
            (.node
              (.leaf 1350 (packHex 0 [
                0x3000000000000165c1f18f1ed9f45d41e,
                0xd4370d80e9408a31c804005a5cf5a3b035d89d8c00ec0016,
                0x9050200016acf018523c266f81030004f2b04fa9d7176130]))
              (.leaf 1351 (packHex 0 [
                0x500000000001ef7e82,
                0xbfd7eecb2a10918182d1f42eec3c9088a080000000000000,
                0x1ef404ac931cb8ac44ffd961040e40053d80e0c0cc356e5f,
                0x8edd7e02a480228003a08a080035be7c3b4944c5f0080001,
                0x40304000d9cf9c3c665686d3808500035bd05d576934e8c8])))
            (.node
              (.leaf 1352 (packHex 0 [
                0xc0000000000000041344ca9bab80e,
                0xf416f32e0ec0c78043198e1000d34b54736bf56032580008,
                0xc4408001b4a5a52581a9fd5bc1070004da48ba758ec0696c]))
              (.leaf 1353 (packHex 0 [
                0x200000,
                0x3be3d668c7a210c55ff2f06e05a801c9907020,
                0x2983137579a98e1ac000084182000614210a8203c0abfa])))))
        (.node
          (.node
            (.node
              (.leaf 1354 0x1000b09f2421462530d02)
              (.leaf 1355 (packHex 0 [
                0x3000000000000995b7a8516495840e57d,
                0xdc3318220dc21742c90402d701e96a2e2098f44001980037,
                0xa06020095452558ac6674bfb810300088ec87530405329a0])))
            (.node
              (.leaf 1356 (packHex 0 [
                0x400000,
                0xa3fa1d15e38e317a81e917d695276410c686494a040,
                0x33cb560721bd81a5f40003f62040032a23cc3b017c36bca]))
              (.leaf 1357 (packHex 0 [
                0x18000000000000a800f011600,
                0x421da4314bff86a070e0417e8403000575f97a9e2cc8ecb2]))))
          (.node
            (.node
              (.leaf 1358 (packHex 0 [
                0x300000000000a649b381da0c2d5ed5dcd,
                0xdc6f1de2c4c370548a041bf7efb28d6b04dfce3001f4004d,
                0x8460200111979718904562764103001e5629713de86187be]))
              (.leaf 1359 (packHex 0 [
                0x200000,
                0x7d04cd9d714b842a3d88a26913c18d014f61c9020,
                0x33f37ce0633268d4c0001c62020008ca197a97cfd1b320])))
            (.node
              (.leaf 1360 (packHex 0 [
                0x3000000000000038e66ad59d245a7b229,
                0x84090ae0acc053d74804005f9ae77ac8d2e9bd2c00c00010,
                0x28504001499d8aecf58bfb4a41030002edecf93ea109f54a]))
              (.leaf 1361 0x1000773e916014938fc76)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1362 (packHex 0 [
                0x200000,
                0x331950b9b0c2a00c9246df47128169c11f3249020,
                0x1111f753ac7410a0140001a4202000227e7c56037eab61a]))
              (.leaf 1363 (packHex 0 [
                0x300000000001adcc07c4bd98124434b83,
                0x9e191fc30283f4534a045e668d823998fc05905c02100055,
                0x10602001b37598e29cafd51b01030004af2f61b36ccc4a4a])))
            (.node
              (.leaf 1364 (packHex 0 [
                0x2c1a7a74001ed0a410c8a04a033c00b3fc7020,
                0xea7380cf072cd2cb0000052182000306fdfa73909b8e62]))
              (.leaf 1365 (packHex 0 [
                0x18000000000000b,
                0xabeac2b2dff2ff94e022f162442bf8223ea9225c4a23f18f,
                0x36aad3bbf50050800ed18c1c014040d2d2d3cf0626c00003,
                0x3440e00515f8c04391b54b93808d00111d565aae6ca4bc46]))))
          (.node
            (.node
              (.leaf 1366 0x12154b3bd9fb1e1150)
              (.leaf 1367 (packHex 0 [
                0xc00000000003dbe5012250996a927187f98be41c6,
                0x51889257141400000000000005e5b634ac582bdbe5461e3c,
                0x2a82980139c8202136fbf36413431c5a7fb008800166f181,
                0x800885ffaac2bbfe1ce50000cd080c0010eb19b17e36ebe2,
                0xe820600093dae1626d50cb244086001e9f6dd328b2d2131e])))
            (.node
              (.leaf 1368 (packHex 0 [
                0xb00000000005fde,
                0xa71aee7aa47f3fa70c0f4b204312041609ca140000000000,
                0x121b776db00bfbcff89ec53be22c29881f2571224000000,
                0x6b72dda9906aca79ce1495c25823200ed69204000,
                0x1d73a8ef3bf3981ea7b5e82801da00711a38,
                0x70c538bbfab074acd278000c8001af0306003ca5996b3068,
                0xddcb1a005400066a286000d1e13975140ce349a0000c3103,
                0x1de21fc5daff48fd7500001706180066f39921fb186560,
                0xa020c001155f1a89d325cd69008b001f3acc43881ce62caa]))
              (.leaf 1369 0))))
        (.node
          (.node
            (.node
              (.leaf 1370 (packHex 0 [
                0xa000000000000704b9,
                0x47fc992b5067df60a9911614c80f969c9100000000000000,
                0x81084d2adc115bbb0638e0a0076801c4c0e1800142403f,
                0xf4b47dc47801500019a8a18033b99e98cdc021952b00000,
                0xb830c000d5f8597d38d42dd6008b000ddee1096d2a8bff94]))
              (.leaf 1371 (packHex 0 [
                0x6000000000011e1290,
                0x8e3412916a9d3d9f9720e32a044bd84a0a0000000000000,
                0x42c76b890ffbe49d938036615414c809d321011a2125b71b,
                0x38dc12d10b8044000b3b8c0c01afa99d1c15998e21a00006,
                0x6c406014e08659bffc3de1940106001978efdcfb508c64ea])))
            (.node
              (.leaf 1372 (packHex 0 [
                0x1000000000000006e9cdb471c,
                0x187da498e34d84b046801dec64020053e3644cbe0a1b5b80]))
              (.leaf 1373 (packHex 0 [
                0xc00000,
                0x6b77ca99426a2e1dc61e0f2b122160c1134b890e0,
                0xba435c0af83a69a7c800019a20d0002269e9fabc125774c]))))
          (.node
            (.node
              (.leaf 1374 (packHex 0 [
                0x1000b1,
                0xe697965246bc2be00600007e628100077264f3c2bcf68dee]))
              (.leaf 1375 (packHex 0 [
                0x1000aa,
                0x5d11d38fb52d66e005600069828100051810a532adcec9a0])))
            (.node
              (.leaf 1376 (packHex 0 [
                0x400000,
                0x55d3132f8ab5ea1b08a37870ae0acc053cd88040,
                0xbfa9979320b884d540000e21840002c2c8972a132477a6]))
              (.leaf 1377 (packHex 0 [
                0x20,
                0x1fcccfda4a6818c2400051820100020a18052f8e9eb886])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1378 (packHex 0 [
                0x400000,
                0x369981fcc92657786a899df0b188217c2283689040,
                0x198eee00c64d7a6e6c000246204004e06b7ee12f533169a]))
              (.leaf 1379 (packHex 0 [
                0x200000,
                0xaca9940cfb3a93f4504f21a11601cd01adfe89020,
                0x1cac3cdad0002445ac0002002020006126c4c92a8708d1a])))
            (.node
              (.leaf 1380 (packHex 0 [
                0x5000000000043c4fbd,
                0xa9ec61a3a8ebadf8db21433444631e0a080000000000000,
                0x70962b18e357f5aceb1a5e1100f4805e488e0c05139c984,
                0xc37b9980b180248003f50a0800422a28610acad7e5a80001,
                0x54306005761aff051d68ee3740850003013895c1b64124c8]))
              (.leaf 1381 0x100026963d4e12090f754)))
          (.node
            (.node
              (.leaf 1382 (packHex 0 [
                0x200000,
                0x3374fa7e60d984446938f04e038000cd787020,
                0x2422fcad41770cc3c0000581820002350d6f08ee66401a]))
              (.leaf 1383 (packHex 0 [
                0x3000000000000d03175fcb6f597a7395f,
                0x995714e1ab417adcc9041588290e44766aa875740164002c,
                0x245020014707de4ad2184575010300046ddb52a0901c172a])))
            (.node
              (.leaf 1384 (packHex 0 [
                0x100000000000003,
                0xbed4ac204d4f3317423cc0e1d42068149cb90188b9c9032c,
                0x753d56d2028040000a1f0c140025c0dbe79d38320a480002,
                0x7c30a001b94053cbb2a96e084089000208eefb92565684ba]))
              (.leaf 1385 (packHex 0 [
                0x40,
                0x9069550f6a2c6586c00041c2030003509e3413d5e792d2])))))
        (.node
          (.node
            (.node
              (.leaf 1386 (packHex 0 [
                0x80000000000006,
                0xda2db7d4fa0c547b6f89bf220c26481b2fe120cb6e2c3745,
                0xdfecfe57b10048800c748c08001adb30057e84cf26f80002,
                0xd8404003065c9fa5d269b7ef40840003d576307fff3814fe]))
              (.leaf 1387 (packHex 0 [
                0x300000000000107bc7eb5c23d60f9cdfd,
                0x52d51641d481b9b2490402d1ce5b0ae20bde414c01780030,
                0xe0602002091aa49b88574cc081030007675c8e381d7fa0b2])))
            (.node
              (.leaf 1388 (packHex 0 [
                0x200c82,
                0xc8477a4c78e91ea0086000dce2830030b63d8a2a876e999e]))
              (.leaf 1389 (packHex 0 [
                0x30000000000001c57bc93fb69c6b8a9a8,
                0x5ee50f411400b7024804032c0aaaa2520391076c0108001b,
                0x28502000c8004ff5e7ff27f181030002aed87c230f0fabe0]))))
          (.node
            (.node
              (.leaf 1390 (packHex 0 [
                0x80000000000000031cbe414b,
                0x9e772344d4c5833029000c26c381000bb7e612cfba60f54a]))
              (.leaf 1391 (packHex 0 [
                0x5f1ad4f37b97c051934c8030800a1906020,
                0x51c0b80565a4d7c400004e18200025a136dbec69cb016])))
            (.node
              (.leaf 1392 (packHex 0 [
                0x1400000000000013365f1895e08c860e61c4cc,
                0x2e82f701884d2026f4018776f2cede9121e0097001ace181,
                0x8001220546ea13af928e0000ea080c0076de89062b16222d,
                0x20206003369c7d288b12b56e408500022da8abf378b4835a]))
              (.leaf 1393 (packHex 0 [
                0x50000000000012cb66,
                0x608110cedf5ba29d1d51521b241852b89080000000000000,
                0xfc9ef46f4d7ea5ac1f5de0bc09300285f0e0c00cc41246,
                0x79251c8abc00188002180a0c003b2a9e986028b02af80000,
                0xdc3060018000bd619c0fc9c2c0850002669fa1b502f787bc]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1394 (packHex 0 [
                0x80000000000000,
                0x92cdbbb44f5fef44296898e18419080d69d100d4dabc6d6b,
                0x74702f943280348007548c080032220fbbeaa102c0e00002,
                0x30400003bf1969e90e4aab8084001fa58f8009678b33e4]))
              (.leaf 1395 (packHex 0 [
                0x600000000000000981d89b5794549,
                0x716e5d9e0f40d10048740e08003a2585dc267c1542b80009,
                0x384040004c91d96f578db28981030004821d447fb557abe6])))
            (.node
              (.leaf 1396 (packHex 0 [
                0x400000,
                0x1013f1d54f91778805f99e70a209c80470d48040,
                0xc4a7fba3851e61fcc0000d01840003e208f94d584c41b8]))
              (.leaf 1397 (packHex 0 [
                0x600000,
                0x5d582198e758627058f3238afb2563c585c2068a060,
                0x560e6d4eeacf1a15280003b620600a100ddca3c9446fefc]))))
          (.node
            (.node
              (.leaf 1398 (packHex 0 [
                0x454d2cdb5f03f085cc83c025c006a,
                0x80602001c82a070890a7411d0102000496e3ddb3d6d538a2]))
              (.leaf 1399 0x3a8c9dd404dd2b256))
            (.node
              (.leaf 1400 (packHex 0 [
                0x380000000000aadbfca42a,
                0x5dabad395da36a090b19ce237e3250600000000000014907,
                0x6c649e911856d61024b0ca0d3c075b9480a0000000000000,
                0x4c7aee1cba20664ac969e09806c8018678e100353748fa,
                0xbe2cc19122001b8002878a0c0029e692e3ccf5db21b00002,
                0x183080017e2afa8226b14457c10700042c3766653fb5b522]))
              (.leaf 1401 0xba565dd8bbf435cb4))))
        (.node
          (.node
            (.node
              (.leaf 1402 0x100041fd0d59af1ad5666)
              (.leaf 1403 (packHex 0 [
                0x400000000008ae1fb246e8482663ac087,
                0x1e1f21a34304856eca0600000000000000178333c2b8d9fe,
                0x11d726b60c409a002b9e8e080225b5be9982adc41b380006,
                0x9040400201a98e5ab14f03ff4084000266432e97a2751c28])))
            (.node
              (.leaf 1404 (packHex 0 [
                0x400000000000b539e54323061fde841de,
                0x162d1e62d3038e874a0600000000000000072b940e161d45,
                0x405aa57e0b408a00246f8e080006675a8ce8f69419b00005,
                0xd4404001aa597c67a26855f48084000553057efecdf0fede]))
              (.leaf 1405 (packHex 0 [
                0x140000000000,
                0x5553a09c8ce1705490a075f43c844102cb4a2020000000,
                0x1121baabef1f0ed61e92b80ca002b5518180107e,
                0xa2822da67c2087000150080c00321f9e803390acf7580000,
                0xa030600070e3bbbb8e5fff8ac0850002f32fb7ffbee2d7e6]))))
          (.node
            (.node
              (.leaf 1406 (packHex 0 [
                0x120000000000044719f73e07a8f,
                0x6393f2826a62ec3e803d8949220000000000000158e6eb1a,
                0x27991a1b2993cbc2d82de01729d203800000000000000361,
                0xeb4d62dcf8a928504d82c021a008b8038608c8319c242a2a,
                0xc088ea00c4001a4030500203326f26906bf167a000278102,
                0x8013b1772a6c0d4f601800003b861400501299d85f7d7dc7,
                0x820a000a19587d75f84344380890003bc337ad632d77e26]))
              (.leaf 1407 (packHex 0 [
                0x5000000000002e7c8f,
                0xf1e825f2c24b755b92315c1c601a35b09080000000000000,
                0x1a5b4f319667c792735a560c0098002ad78e0c028f783f9,
                0x3a7a75ac9400198002300a0c0085228e16ba2c029fd80000,
                0xe43060012e0e8bb7276474e7008500032a89bcf2205013d4])))
            (.node
              (.leaf 1408 (packHex 0 [
                0x400000,
                0x24b3f346f0b492c7756a75bb2f22635c84c0cc4a040,
                0x3604dae9d5023242ec00035e2040010b19769d945f456e6]))
              (.leaf 1409 0x100055e1f0d4be21f7b78))))))

/-- Kernel-checked Algorithm 1 certificate for `1346 ≤ b ≤ 1409`. -/
theorem certChunk_021_ok : ∃ node : CertNode, verifyNode node 1346 1409 = true :=
  ⟨certChunk_021, by decide⟩

end Papers.arxiv_2406_06191
