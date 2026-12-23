import Broadcast.D33
import Broadcast.Dual

open Broadcast.Grid Broadcast.Branch
namespace Broadcast.Board.EdgeCost
set_option maxHeartbeats 6500000

private def node0 : Tree := .fork 20756737 (.leaf 20756737) (.leaf 18274873)
private def node1 : Tree := .fork 14908483 (.leaf 11198653) (.leaf 14908483)
private def node2 : Tree := .fork 20756737 node0 node1
private def node3 : Tree := .fork 18274873 (.leaf 18274873) (.leaf 1)
private def node4 : Tree := .fork 14908483 (.leaf 14908483) (.leaf 1)
private def node5 : Tree := .fork 18274873 node3 node4
private def node6 : Tree := .fork 20756737 node2 node5
private def node7 : Tree := .fork 20756737 (.leaf 20756737) (.leaf 19367113)
private def node8 : Tree := .fork 17876701 (.leaf 17876701) (.leaf 11381329)
private def node9 : Tree := .fork 20756737 node7 node8
private def node10 : Tree := .fork 15850339 (.leaf 15850339) (.leaf 10803169)
private def node11 : Tree := .fork 20756737 (.leaf 20756737) node10
private def node12 : Tree := .fork 20756737 node9 node11
private def node13 : Tree := .fork 20756737 node6 node12
private def node14 : Tree := .fork 17876701 (.leaf 17876701) (.leaf 15850339)
private def node15 : Tree := .fork 20756737 (.leaf 20756737) node14
private def node16 : Tree := .fork 20756737 (.leaf 19367113) (.leaf 20756737)
private def node17 : Tree := .fork 11381329 (.leaf 11381329) (.leaf 10803169)
private def node18 : Tree := .fork 20756737 node16 node17
private def node19 : Tree := .fork 20756737 node15 node18
private def node20 : Tree := .fork 14274553 (.leaf 1) (.leaf 14274553)
private def node21 : Tree := .fork 14672533 (.leaf 1) (.leaf 14672533)
private def node22 : Tree := .fork 14672533 node20 node21
private def node23 : Tree := .fork 14274553 (.leaf 14274553) (.leaf 1)
private def node24 : Tree := .fork 14672533 (.leaf 14672533) (.leaf 1)
private def node25 : Tree := .fork 14672533 node23 node24
private def node26 : Tree := .fork 14672533 node22 node25
private def node27 : Tree := .fork 20756737 node19 node26
private def node28 : Tree := .fork 20756737 node13 node27
private def node29 : Tree := .fork 10955845 (.leaf 0) (.leaf 10955845)
private def node30 : Tree := .fork 10378369 (.leaf 10378369) (.leaf 8286931)
private def node31 : Tree := .fork 10955845 node29 node30
private def node32 : Tree := .fork 10378369 (.leaf 10378369) (.leaf 1)
private def node33 : Tree := .fork 10378369 (.leaf 1) node32
private def node34 : Tree := .fork 10955845 node31 node33
private def node35 : Tree := .fork 14931301 (.leaf 8219311) (.leaf 14931301)
private def node36 : Tree := .fork 14931301 node35 node32
private def node37 : Tree := .fork 14931301 node36 node33
private def node38 : Tree := .fork 14931301 node34 node37
private def node39 : Tree := .fork 18512158 (.leaf 18512158) (.leaf 9821338)
private def node40 : Tree := .fork 12469807 (.leaf 12469807) (.leaf 10378369)
private def node41 : Tree := .fork 18512158 node39 node40
private def node42 : Tree := .fork 10378369 (.leaf 1) (.leaf 10378369)
private def node43 : Tree := .fork 10378369 (.leaf 1) node42
private def node44 : Tree := .fork 18512158 node41 node43
private def node45 : Tree := .fork 20724565 (.leaf 16360633) (.leaf 20724565)
private def node46 : Tree := .fork 16599223 (.leaf 16599223) (.leaf 10378369)
private def node47 : Tree := .fork 20724565 node45 node46
private def node48 : Tree := .fork 20724565 node47 node43
private def node49 : Tree := .fork 20724565 node44 node48
private def node50 : Tree := .fork 20724565 node38 node49
private def node51 : Tree := .fork 18512158 node34 node44
private def node52 : Tree := .fork 20724565 node37 node48
private def node53 : Tree := .fork 20724565 node51 node52
private def node54 : Tree := .fork 9800893 (.leaf 9800893) (.leaf 1826362)
private def node55 : Tree := .fork 9800893 (.leaf 0) node54
private def node56 : Tree := .fork 10378369 (.leaf 2481865) (.leaf 10378369)
private def node57 : Tree := .fork 10378369 node56 (.leaf 1)
private def node58 : Tree := .fork 10378369 node55 node57
private def node59 : Tree := .fork 10378369 (.leaf 0) (.leaf 10378369)
private def node60 : Tree := .fork 5825437 (.leaf 5825437) (.leaf 1)
private def node61 : Tree := .fork 10378369 node59 node60
private def node62 : Tree := .fork 4906399 (.leaf 4906399) (.leaf 1)
private def node63 : Tree := .fork 10378369 node42 node62
private def node64 : Tree := .fork 10378369 node61 node63
private def node65 : Tree := .fork 10378369 node58 node64
private def node66 : Tree := .fork 9109039 (.leaf 2244580) (.leaf 9109039)
private def node67 : Tree := .fork 9109039 node66 (.leaf 1)
private def node68 : Tree := .fork 1389625 (.leaf 1389625) (.leaf 1)
private def node69 : Tree := .fork 6482185 (.leaf 6482185) (.leaf 1)
private def node70 : Tree := .fork 6482185 node68 node69
private def node71 : Tree := .fork 9109039 node67 node70
private def node72 : Tree := .fork 9953569 (.leaf 9375409) (.leaf 9953569)
private def node73 : Tree := .fork 6084205 (.leaf 6084205) (.leaf 1)
private def node74 : Tree := .fork 9953569 node72 node73
private def node75 : Tree := .fork 9953569 (.leaf 1) node74
private def node76 : Tree := .fork 9953569 node71 node75
private def node77 : Tree := .fork 10378369 node65 node76
private def node78 : Tree := .fork 9558085 (.leaf 0) (.leaf 9558085)
private def node79 : Tree := .fork 5848255 (.leaf 0) (.leaf 5848255)
private def node80 : Tree := .fork 9558085 node78 node79
private def node81 : Tree := .fork 5848255 node79 (.leaf 1)
private def node82 : Tree := .fork 9558085 node80 node81
private def node83 : Tree := .fork 12537427 (.leaf 12537427) (.leaf 2880037)
private def node84 : Tree := .fork 4396105 (.leaf 4396105) (.leaf 1)
private def node85 : Tree := .fork 12537427 node83 node84
private def node86 : Tree := .fork 32173 (.leaf 32173) (.leaf 1)
private def node87 : Tree := .fork 32173 (.leaf 1) node86
private def node88 : Tree := .fork 12537427 node85 node87
private def node89 : Tree := .fork 12537427 node82 node88
private def node90 : Tree := .fork 12537427 node83 (.leaf 1)
private def node91 : Tree := .fork 4396105 node84 node86
private def node92 : Tree := .fork 12537427 node90 node91
private def node93 : Tree := .fork 4157515 (.leaf 4157515) (.leaf 1)
private def node94 : Tree := .fork 4157515 (.leaf 1) node93
private def node95 : Tree := .fork 4157515 node93 (.leaf 1)
private def node96 : Tree := .fork 4157515 node94 node95
private def node97 : Tree := .fork 12537427 node92 node96
private def node98 : Tree := .fork 12537427 node89 node97
private def node99 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 4134265)
private def node100 : Tree := .fork 4134265 (.leaf 4134265) (.leaf 1)
private def node101 : Tree := .fork 14335753 node99 node100
private def node102 : Tree := .fork 6019225 (.leaf 4272331) (.leaf 6019225)
private def node103 : Tree := .fork 5146393 (.leaf 1783723) (.leaf 5146393)
private def node104 : Tree := .fork 6019225 node102 node103
private def node105 : Tree := .fork 14335753 node101 node104
private def node106 : Tree := .fork 4272331 (.leaf 4272331) (.leaf 1783723)
private def node107 : Tree := .fork 6019225 (.leaf 6019225) (.leaf 5146393)
private def node108 : Tree := .fork 6019225 node106 node107
private def node109 : Tree := .fork 3424633 (.leaf 1) (.leaf 3424633)
private def node110 : Tree := .fork 3424633 (.leaf 3424633) (.leaf 1)
private def node111 : Tree := .fork 3424633 node109 node110
private def node112 : Tree := .fork 6019225 node108 node111
private def node113 : Tree := .fork 14335753 node105 node112
private def node114 : Tree := .fork 9946657 (.leaf 9946657) (.leaf 6467617)
private def node115 : Tree := .fork 6467617 (.leaf 6467617) (.leaf 1)
private def node116 : Tree := .fork 9946657 node114 node115
private def node117 : Tree := .fork 3957385 (.leaf 1) (.leaf 3957385)
private def node118 : Tree := .fork 6067273 (.leaf 1854091) (.leaf 6067273)
private def node119 : Tree := .fork 6067273 node117 node118
private def node120 : Tree := .fork 9946657 node116 node119
private def node121 : Tree := .fork 1854091 (.leaf 1) (.leaf 1854091)
private def node122 : Tree := .fork 6067273 (.leaf 3957385) (.leaf 6067273)
private def node123 : Tree := .fork 6067273 node121 node122
private def node124 : Tree := .fork 6774871 (.leaf 1) (.leaf 6774871)
private def node125 : Tree := .fork 6774871 (.leaf 6774871) (.leaf 1)
private def node126 : Tree := .fork 6774871 node124 node125
private def node127 : Tree := .fork 6774871 node123 node126
private def node128 : Tree := .fork 9946657 node120 node127
private def node129 : Tree := .fork 14335753 node113 node128
private def node130 : Tree := .fork 13867288 (.leaf 13867288) (.leaf 2843536)
private def node131 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 757357)
private def node132 : Tree := .fork 14335753 node130 node131
private def node133 : Tree := .fork 11951296 (.leaf 11951296) (.leaf 4960345)
private def node134 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 4960345)
private def node135 : Tree := .fork 14335753 node133 node134
private def node136 : Tree := .fork 14335753 node132 node135
private def node137 : Tree := .fork 14335753 (.leaf 12607261) (.leaf 14335753)
private def node138 : Tree := .fork 12255433 (.leaf 2026753) (.leaf 12255433)
private def node139 : Tree := .fork 14335753 node137 node138
private def node140 : Tree := .fork 8938981 (.leaf 8938981) (.leaf 6731449)
private def node141 : Tree := .fork 10084741 (.leaf 10084741) (.leaf 7460089)
private def node142 : Tree := .fork 10084741 node140 node141
private def node143 : Tree := .fork 14335753 node139 node142
private def node144 : Tree := .fork 14335753 node136 node143
private def node145 : Tree := .fork 12608209 (.leaf 7770793) (.leaf 12608209)
private def node146 : Tree := .fork 14335753 node145 (.leaf 14335753)
private def node147 : Tree := .fork 7521889 (.leaf 7521889) (.leaf 4382185)
private def node148 : Tree := .fork 12514321 (.leaf 10457518) (.leaf 12514321)
private def node149 : Tree := .fork 12514321 node147 node148
private def node150 : Tree := .fork 14335753 node146 node149
private def node151 : Tree := .fork 13711393 (.leaf 11354581) (.leaf 13711393)
private def node152 : Tree := .fork 14335753 (.leaf 12466021) (.leaf 14335753)
private def node153 : Tree := .fork 14335753 node151 node152
private def node154 : Tree := .fork 8183449 (.leaf 7521889) (.leaf 8183449)
private def node155 : Tree := .fork 10084741 (.leaf 10084741) (.leaf 7927369)
private def node156 : Tree := .fork 10084741 node154 node155
private def node157 : Tree := .fork 14335753 node153 node156
private def node158 : Tree := .fork 14335753 node150 node157
private def node159 : Tree := .fork 14335753 node144 node158
private def node160 : Tree := .fork 14335753 node129 node159
private def node161 : Tree := .fork 14335753 (.leaf 13867288) (.leaf 14335753)
private def node162 : Tree := .fork 2843536 (.leaf 2843536) (.leaf 757357)
private def node163 : Tree := .fork 14335753 node161 node162
private def node164 : Tree := .fork 12607261 (.leaf 12607261) (.leaf 2026753)
private def node165 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 12255433)
private def node166 : Tree := .fork 14335753 node164 node165
private def node167 : Tree := .fork 14335753 node163 node166
private def node168 : Tree := .fork 14335753 (.leaf 11951296) (.leaf 14335753)
private def node169 : Tree := .fork 14335753 node168 (.leaf 4960345)
private def node170 : Tree := .fork 10084741 (.leaf 8938981) (.leaf 10084741)
private def node171 : Tree := .fork 7460089 (.leaf 6731449) (.leaf 7460089)
private def node172 : Tree := .fork 10084741 node170 node171
private def node173 : Tree := .fork 14335753 node169 node172
private def node174 : Tree := .fork 14335753 node167 node173
private def node175 : Tree := .fork 14335753 (.leaf 7770793) (.leaf 14335753)
private def node176 : Tree := .fork 14335753 (.leaf 12608209) (.leaf 14335753)
private def node177 : Tree := .fork 14335753 node175 node176
private def node178 : Tree := .fork 12466021 (.leaf 11354581) (.leaf 12466021)
private def node179 : Tree := .fork 14335753 (.leaf 13711393) (.leaf 14335753)
private def node180 : Tree := .fork 14335753 node178 node179
private def node181 : Tree := .fork 14335753 node177 node180
private def node182 : Tree := .fork 10457518 (.leaf 7521889) (.leaf 10457518)
private def node183 : Tree := .fork 12514321 (.leaf 4382185) (.leaf 12514321)
private def node184 : Tree := .fork 12514321 node182 node183
private def node185 : Tree := .fork 10084741 (.leaf 7521889) (.leaf 10084741)
private def node186 : Tree := .fork 8183449 (.leaf 8183449) (.leaf 7927369)
private def node187 : Tree := .fork 10084741 node185 node186
private def node188 : Tree := .fork 12514321 node184 node187
private def node189 : Tree := .fork 14335753 node181 node188
private def node190 : Tree := .fork 14335753 node174 node189
private def node191 : Tree := .fork 13569466 (.leaf 1) (.leaf 13569466)
private def node192 : Tree := .fork 13569466 (.leaf 13569466) (.leaf 1)
private def node193 : Tree := .fork 13569466 node191 node192
private def node194 : Tree := .fork 14335753 node193 (.leaf 14335753)
private def node195 : Tree := .fork 14335753 (.leaf 1) (.leaf 14335753)
private def node196 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 1)
private def node197 : Tree := .fork 14335753 node195 node196
private def node198 : Tree := .fork 14335753 (.leaf 14335753) node197
private def node199 : Tree := .fork 14335753 node194 node198
private def node200 : Tree := .fork 13530358 (.leaf 1) (.leaf 13530358)
private def node201 : Tree := .fork 13530358 (.leaf 13530358) (.leaf 1)
private def node202 : Tree := .fork 13530358 node200 node201
private def node203 : Tree := .fork 14335753 node202 (.leaf 14335753)
private def node204 : Tree := .fork 14335753 node203 node198
private def node205 : Tree := .fork 14335753 node199 node204
private def node206 : Tree := .fork 14335753 node190 node205
private def node207 : Tree := .fork 14335753 node160 node206
private def node208 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 346993)
private def node209 : Tree := .fork 346993 (.leaf 346993) (.leaf 1)
private def node210 : Tree := .fork 14335753 node208 node209
private def node211 : Tree := .fork 7270009 (.leaf 7270009) (.leaf 1)
private def node212 : Tree := .fork 7667821 (.leaf 7667821) (.leaf 6978289)
private def node213 : Tree := .fork 7667821 node211 node212
private def node214 : Tree := .fork 14335753 node210 node213
private def node215 : Tree := .fork 7667821 (.leaf 7270009) (.leaf 7667821)
private def node216 : Tree := .fork 6978289 (.leaf 1) (.leaf 6978289)
private def node217 : Tree := .fork 7667821 node215 node216
private def node218 : Tree := .fork 691843 (.leaf 1) (.leaf 691843)
private def node219 : Tree := .fork 691843 (.leaf 691843) (.leaf 1)
private def node220 : Tree := .fork 691843 node218 node219
private def node221 : Tree := .fork 7667821 node217 node220
private def node222 : Tree := .fork 14335753 node214 node221
private def node223 : Tree := .fork 14335753 (.leaf 1157983) (.leaf 14335753)
private def node224 : Tree := .fork 14335753 node223 node196
private def node225 : Tree := .fork 9057289 (.leaf 9057289) (.leaf 5474317)
private def node226 : Tree := .fork 9690061 (.leaf 9690061) (.leaf 9097549)
private def node227 : Tree := .fork 9690061 node225 node226
private def node228 : Tree := .fork 14335753 node224 node227
private def node229 : Tree := .fork 9690061 (.leaf 9057289) (.leaf 9690061)
private def node230 : Tree := .fork 9097549 (.leaf 5474317) (.leaf 9097549)
private def node231 : Tree := .fork 9690061 node229 node230
private def node232 : Tree := .fork 9690061 node231 (.leaf 1)
private def node233 : Tree := .fork 14335753 node228 node232
private def node234 : Tree := .fork 14335753 node222 node233
private def node235 : Tree := .fork 7853569 (.leaf 1) (.leaf 7853569)
private def node236 : Tree := .fork 7853569 node235 node235
private def node237 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 11338693)
private def node238 : Tree := .fork 12508873 (.leaf 12508873) (.leaf 9511813)
private def node239 : Tree := .fork 14335753 node237 node238
private def node240 : Tree := .fork 14335753 node236 node239
private def node241 : Tree := .fork 13271086 (.leaf 13271086) (.leaf 4832893)
private def node242 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 14077033)
private def node243 : Tree := .fork 14335753 node241 node242
private def node244 : Tree := .fork 11553193 (.leaf 8515453) (.leaf 11553193)
private def node245 : Tree := .fork 14335753 node244 (.leaf 14335753)
private def node246 : Tree := .fork 14335753 node243 node245
private def node247 : Tree := .fork 14335753 node240 node246
private def node248 : Tree := .fork 11761006 (.leaf 11761006) (.leaf 10339783)
private def node249 : Tree := .fork 11739886 (.leaf 11739886) (.leaf 10318663)
private def node250 : Tree := .fork 11761006 node248 node249
private def node251 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 12215173)
private def node252 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 11354533)
private def node253 : Tree := .fork 14335753 node251 node252
private def node254 : Tree := .fork 14335753 node250 node253
private def node255 : Tree := .fork 13020616 (.leaf 13020616) (.leaf 10869433)
private def node256 : Tree := .fork 14335753 node255 (.leaf 14335753)
private def node257 : Tree := .fork 11811913 (.leaf 8975161) (.leaf 11811913)
private def node258 : Tree := .fork 14335753 node257 (.leaf 14335753)
private def node259 : Tree := .fork 14335753 node256 node258
private def node260 : Tree := .fork 14335753 node254 node259
private def node261 : Tree := .fork 14335753 node247 node260
private def node262 : Tree := .fork 14335753 node234 node261
private def node263 : Tree := .fork 14335753 (.leaf 13271086) (.leaf 14335753)
private def node264 : Tree := .fork 14077033 (.leaf 4832893) (.leaf 14077033)
private def node265 : Tree := .fork 14335753 node263 node264
private def node266 : Tree := .fork 14335753 node235 node265
private def node267 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 12508873)
private def node268 : Tree := .fork 11338693 (.leaf 11338693) (.leaf 9511813)
private def node269 : Tree := .fork 14335753 node267 node268
private def node270 : Tree := .fork 14335753 (.leaf 8515453) (.leaf 14335753)
private def node271 : Tree := .fork 14335753 (.leaf 11553193) (.leaf 14335753)
private def node272 : Tree := .fork 14335753 node270 node271
private def node273 : Tree := .fork 14335753 node269 node272
private def node274 : Tree := .fork 14335753 node266 node273
private def node275 : Tree := .fork 11761006 (.leaf 11761006) (.leaf 11739886)
private def node276 : Tree := .fork 10339783 (.leaf 10339783) (.leaf 10318663)
private def node277 : Tree := .fork 11761006 node275 node276
private def node278 : Tree := .fork 14335753 (.leaf 13020616) (.leaf 14335753)
private def node279 : Tree := .fork 14335753 (.leaf 10869433) (.leaf 14335753)
private def node280 : Tree := .fork 14335753 node278 node279
private def node281 : Tree := .fork 14335753 node277 node280
private def node282 : Tree := .fork 12215173 (.leaf 12215173) (.leaf 11354533)
private def node283 : Tree := .fork 14335753 (.leaf 14335753) node282
private def node284 : Tree := .fork 14335753 (.leaf 8975161) (.leaf 14335753)
private def node285 : Tree := .fork 14335753 (.leaf 11811913) (.leaf 14335753)
private def node286 : Tree := .fork 14335753 node284 node285
private def node287 : Tree := .fork 14335753 node283 node286
private def node288 : Tree := .fork 14335753 node281 node287
private def node289 : Tree := .fork 14335753 node274 node288
private def node290 : Tree := .fork 14335753 (.leaf 12602761) (.leaf 14335753)
private def node291 : Tree := .fork 14335753 node290 (.leaf 14335753)
private def node292 : Tree := .fork 14335753 node197 node291
private def node293 : Tree := .fork 14335753 node291 node197
private def node294 : Tree := .fork 14335753 node292 node293
private def node295 : Tree := .fork 14335753 node197 (.leaf 14335753)
private def node296 : Tree := .fork 14335753 node295 node198
private def node297 : Tree := .fork 14335753 node294 node296
private def node298 : Tree := .fork 14335753 node289 node297
private def node299 : Tree := .fork 14335753 node262 node298
private def node300 : Tree := .fork 14335753 node207 node299
private def node301 : Tree := .fork 7167877 (.leaf 0) (.leaf 7167877)
private def node302 : Tree := .fork 7167877 (.leaf 7167877) (.leaf 1)
private def node303 : Tree := .fork 7167877 node301 node302
private def node304 : Tree := .fork 4518007 (.leaf 4518007) (.leaf 1)
private def node305 : Tree := .fork 2509321 (.leaf 1) (.leaf 2509321)
private def node306 : Tree := .fork 4518007 node304 node305
private def node307 : Tree := .fork 7167877 node303 node306
private def node308 : Tree := .fork 4518007 node306 (.leaf 1)
private def node309 : Tree := .fork 7167877 node307 node308
private def node310 : Tree := .fork 6820885 (.leaf 1) (.leaf 6820885)
private def node311 : Tree := .fork 6820885 (.leaf 6820885) (.leaf 1)
private def node312 : Tree := .fork 6820885 node310 node311
private def node313 : Tree := .fork 6820885 node312 (.leaf 1)
private def node314 : Tree := .fork 6820885 node313 (.leaf 1)
private def node315 : Tree := .fork 7167877 node309 node314
private def node316 : Tree := .fork 9349615 (.leaf 7895419) (.leaf 9349615)
private def node317 : Tree := .fork 9349615 (.leaf 1) (.leaf 9349615)
private def node318 : Tree := .fork 9349615 node316 node317
private def node319 : Tree := .fork 11279551 (.leaf 11279551) (.leaf 1)
private def node320 : Tree := .fork 11279551 (.leaf 1) node319
private def node321 : Tree := .fork 11279551 node318 node320
private def node322 : Tree := .fork 9474841 (.leaf 1272967) (.leaf 9474841)
private def node323 : Tree := .fork 14335753 node322 node195
private def node324 : Tree := .fork 7289293 (.leaf 1) (.leaf 7289293)
private def node325 : Tree := .fork 330001 (.leaf 330001) (.leaf 1)
private def node326 : Tree := .fork 7289293 node324 node325
private def node327 : Tree := .fork 14335753 node323 node326
private def node328 : Tree := .fork 14335753 node321 node327
private def node329 : Tree := .fork 8460967 (.leaf 453259) (.leaf 8460967)
private def node330 : Tree := .fork 189589 (.leaf 1) (.leaf 189589)
private def node331 : Tree := .fork 8460967 node329 node330
private def node332 : Tree := .fork 8460967 node331 (.leaf 1)
private def node333 : Tree := .fork 1064668 (.leaf 1064668) (.leaf 1)
private def node334 : Tree := .fork 1064668 node333 (.leaf 1)
private def node335 : Tree := .fork 1064668 node334 (.leaf 1)
private def node336 : Tree := .fork 8460967 node332 node335
private def node337 : Tree := .fork 14335753 node328 node336
private def node338 : Tree := .fork 14335753 node315 node337
private def node339 : Tree := .fork 7895419 (.leaf 7895419) (.leaf 1)
private def node340 : Tree := .fork 9349615 node339 (.leaf 9349615)
private def node341 : Tree := .fork 1272967 (.leaf 1272967) (.leaf 1)
private def node342 : Tree := .fork 14335753 (.leaf 9474841) (.leaf 14335753)
private def node343 : Tree := .fork 14335753 node341 node342
private def node344 : Tree := .fork 14335753 node340 node343
private def node345 : Tree := .fork 11279551 (.leaf 1) (.leaf 11279551)
private def node346 : Tree := .fork 11279551 node345 (.leaf 1)
private def node347 : Tree := .fork 330001 (.leaf 1) (.leaf 330001)
private def node348 : Tree := .fork 7289293 (.leaf 7289293) (.leaf 1)
private def node349 : Tree := .fork 7289293 node347 node348
private def node350 : Tree := .fork 11279551 node346 node349
private def node351 : Tree := .fork 14335753 node344 node350
private def node352 : Tree := .fork 453259 (.leaf 453259) (.leaf 1)
private def node353 : Tree := .fork 8460967 (.leaf 8460967) (.leaf 189589)
private def node354 : Tree := .fork 8460967 node352 node353
private def node355 : Tree := .fork 8460967 node354 node334
private def node356 : Tree := .fork 8460967 node355 (.leaf 1)
private def node357 : Tree := .fork 14335753 node351 node356
private def node358 : Tree := .fork 5759719 (.leaf 1) (.leaf 5759719)
private def node359 : Tree := .fork 5759719 (.leaf 5759719) (.leaf 1)
private def node360 : Tree := .fork 5759719 node358 node359
private def node361 : Tree := .fork 14335753 (.leaf 1) node196
private def node362 : Tree := .fork 14335753 node360 node361
private def node363 : Tree := .fork 14335753 node195 (.leaf 1)
private def node364 : Tree := .fork 2917201 (.leaf 1) (.leaf 2917201)
private def node365 : Tree := .fork 2917201 (.leaf 2917201) (.leaf 1)
private def node366 : Tree := .fork 2917201 node364 node365
private def node367 : Tree := .fork 14335753 node363 node366
private def node368 : Tree := .fork 14335753 node362 node367
private def node369 : Tree := .fork 5987635 (.leaf 1) (.leaf 5987635)
private def node370 : Tree := .fork 5987635 (.leaf 5987635) (.leaf 1)
private def node371 : Tree := .fork 5987635 node369 node370
private def node372 : Tree := .fork 5987635 node371 (.leaf 1)
private def node373 : Tree := .fork 5987635 node372 (.leaf 1)
private def node374 : Tree := .fork 14335753 node368 node373
private def node375 : Tree := .fork 14335753 node357 node374
private def node376 : Tree := .fork 14335753 node338 node375
private def node377 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 10294405)
private def node378 : Tree := .fork 10294405 (.leaf 10294405) (.leaf 1)
private def node379 : Tree := .fork 14335753 node377 node378
private def node380 : Tree := .fork 9572191 (.leaf 9572191) (.leaf 1)
private def node381 : Tree := .fork 9572191 (.leaf 1) node380
private def node382 : Tree := .fork 14335753 node379 node381
private def node383 : Tree := .fork 9572191 (.leaf 1) (.leaf 9572191)
private def node384 : Tree := .fork 9572191 node383 (.leaf 1)
private def node385 : Tree := .fork 9572191 node384 (.leaf 1)
private def node386 : Tree := .fork 14335753 node382 node385
private def node387 : Tree := .fork 7397713 (.leaf 7397713) (.leaf 1)
private def node388 : Tree := .fork 7397713 node387 (.leaf 1)
private def node389 : Tree := .fork 7397713 node388 (.leaf 1)
private def node390 : Tree := .fork 7397713 node389 (.leaf 1)
private def node391 : Tree := .fork 14335753 node386 node390
private def node392 : Tree := .fork 14033257 (.leaf 5471803) (.leaf 14033257)
private def node393 : Tree := .fork 14335753 (.leaf 14335753) node392
private def node394 : Tree := .fork 2175613 (.leaf 2175613) (.leaf 1)
private def node395 : Tree := .fork 14335753 node394 node196
private def node396 : Tree := .fork 14335753 node393 node395
private def node397 : Tree := .fork 14335753 (.leaf 6944953) (.leaf 14335753)
private def node398 : Tree := .fork 14335753 node397 node195
private def node399 : Tree := .fork 14335753 node398 (.leaf 1)
private def node400 : Tree := .fork 14335753 node396 node399
private def node401 : Tree := .fork 3466321 (.leaf 3466321) (.leaf 1)
private def node402 : Tree := .fork 3466321 (.leaf 1) node401
private def node403 : Tree := .fork 3466321 node402 (.leaf 1)
private def node404 : Tree := .fork 3466321 (.leaf 1) node403
private def node405 : Tree := .fork 14335753 node400 node404
private def node406 : Tree := .fork 14335753 node391 node405
private def node407 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 5471803)
private def node408 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 14033257)
private def node409 : Tree := .fork 14335753 node407 node408
private def node410 : Tree := .fork 6944953 (.leaf 6944953) (.leaf 1)
private def node411 : Tree := .fork 14335753 node410 (.leaf 14335753)
private def node412 : Tree := .fork 14335753 node409 node411
private def node413 : Tree := .fork 14335753 (.leaf 2175613) (.leaf 14335753)
private def node414 : Tree := .fork 14335753 node413 (.leaf 1)
private def node415 : Tree := .fork 14335753 node414 (.leaf 1)
private def node416 : Tree := .fork 14335753 node412 node415
private def node417 : Tree := .fork 3466321 (.leaf 1) (.leaf 3466321)
private def node418 : Tree := .fork 3466321 node417 (.leaf 1)
private def node419 : Tree := .fork 3466321 (.leaf 1) node418
private def node420 : Tree := .fork 3466321 node419 (.leaf 1)
private def node421 : Tree := .fork 14335753 node416 node420
private def node422 : Tree := .fork 14335753 node197 node361
private def node423 : Tree := .fork 14335753 node363 (.leaf 1)
private def node424 : Tree := .fork 14335753 node422 node423
private def node425 : Tree := .fork 14335753 node424 (.leaf 1)
private def node426 : Tree := .fork 14335753 node421 node425
private def node427 : Tree := .fork 14335753 node406 node426
private def node428 : Tree := .fork 14335753 node376 node427
private def node429 : Tree := .fork 3691549 (.leaf 0) (.leaf 3691549)
private def node430 : Tree := .fork 6321049 (.leaf 5539729) (.leaf 6321049)
private def node431 : Tree := .fork 6321049 node429 node430
private def node432 : Tree := .fork 8154409 (.leaf 8154409) (.leaf 474865)
private def node433 : Tree := .fork 10747915 (.leaf 2841961) (.leaf 10747915)
private def node434 : Tree := .fork 10747915 node432 node433
private def node435 : Tree := .fork 10747915 node431 node434
private def node436 : Tree := .fork 7167877 (.leaf 7167877) (.leaf 5180593)
private def node437 : Tree := .fork 11151889 (.leaf 11151889) (.leaf 1)
private def node438 : Tree := .fork 11151889 node436 node437
private def node439 : Tree := .fork 7167877 (.leaf 7167877) (.leaf 5478913)
private def node440 : Tree := .fork 11427439 (.leaf 11427439) (.leaf 1)
private def node441 : Tree := .fork 11427439 node439 node440
private def node442 : Tree := .fork 11427439 node438 node441
private def node443 : Tree := .fork 11427439 node435 node442
private def node444 : Tree := .fork 13671079 (.leaf 9817747) (.leaf 13671079)
private def node445 : Tree := .fork 13062787 (.leaf 13062787) (.leaf 1)
private def node446 : Tree := .fork 13671079 node444 node445
private def node447 : Tree := .fork 11586319 (.leaf 11586319) (.leaf 4763563)
private def node448 : Tree := .fork 11586319 node447 (.leaf 1)
private def node449 : Tree := .fork 13671079 node446 node448
private def node450 : Tree := .fork 7167877 (.leaf 7167877) (.leaf 3186733)
private def node451 : Tree := .fork 2559571 (.leaf 2559571) (.leaf 1)
private def node452 : Tree := .fork 7167877 node450 node451
private def node453 : Tree := .fork 7167877 (.leaf 7167877) (.leaf 2749813)
private def node454 : Tree := .fork 7167877 node453 (.leaf 1)
private def node455 : Tree := .fork 7167877 node452 node454
private def node456 : Tree := .fork 13671079 node449 node455
private def node457 : Tree := .fork 13671079 node443 node456
private def node458 : Tree := .fork 468466 (.leaf 468466) (.leaf 1)
private def node459 : Tree := .fork 468466 node458 (.leaf 1)
private def node460 : Tree := .fork 468466 node459 (.leaf 1)
private def node461 : Tree := .fork 7167877 node302 (.leaf 1)
private def node462 : Tree := .fork 7167877 node461 node461
private def node463 : Tree := .fork 7167877 node460 node462
private def node464 : Tree := .fork 1315138 (.leaf 1315138) (.leaf 1)
private def node465 : Tree := .fork 1315138 (.leaf 1) node464
private def node466 : Tree := .fork 14335753 node196 node465
private def node467 : Tree := .fork 14335753 node466 node462
private def node468 : Tree := .fork 14335753 node463 node467
private def node469 : Tree := .fork 14335753 node457 node468
private def node470 : Tree := .fork 14335753 (.leaf 4518226) node195
private def node471 : Tree := .fork 8971198 (.leaf 8971198) (.leaf 1)
private def node472 : Tree := .fork 14335753 (.leaf 3517666) (.leaf 14335753)
private def node473 : Tree := .fork 14335753 node471 node472
private def node474 : Tree := .fork 14335753 node470 node473
private def node475 : Tree := .fork 3147889 (.leaf 3147889) (.leaf 1160605)
private def node476 : Tree := .fork 8328481 (.leaf 8328481) (.leaf 1)
private def node477 : Tree := .fork 8328481 node475 node476
private def node478 : Tree := .fork 3343249 (.leaf 3343249) (.leaf 1355965)
private def node479 : Tree := .fork 8983201 (.leaf 8983201) (.leaf 1)
private def node480 : Tree := .fork 8983201 node478 node479
private def node481 : Tree := .fork 8983201 node477 node480
private def node482 : Tree := .fork 14335753 node474 node481
private def node483 : Tree := .fork 11826433 (.leaf 7973101) (.leaf 11826433)
private def node484 : Tree := .fork 14335753 node483 node196
private def node485 : Tree := .fork 14335753 (.leaf 10482421) (.leaf 14335753)
private def node486 : Tree := .fork 14335753 node485 node196
private def node487 : Tree := .fork 14335753 node484 node486
private def node488 : Tree := .fork 11149021 (.leaf 11149021) (.leaf 7167877)
private def node489 : Tree := .fork 14005753 (.leaf 14005753) (.leaf 1)
private def node490 : Tree := .fork 14005753 node488 node489
private def node491 : Tree := .fork 11585941 (.leaf 11585941) (.leaf 7167877)
private def node492 : Tree := .fork 14335753 node491 node196
private def node493 : Tree := .fork 14335753 node490 node492
private def node494 : Tree := .fork 14335753 node487 node493
private def node495 : Tree := .fork 14335753 node482 node494
private def node496 : Tree := .fork 10102594 (.leaf 10102594) (.leaf 1)
private def node497 : Tree := .fork 2080321 (.leaf 1) (.leaf 2080321)
private def node498 : Tree := .fork 10102594 node496 node497
private def node499 : Tree := .fork 10102594 node498 (.leaf 1)
private def node500 : Tree := .fork 7167877 (.leaf 1) (.leaf 7167877)
private def node501 : Tree := .fork 7167877 node500 (.leaf 1)
private def node502 : Tree := .fork 5623969 (.leaf 805396) (.leaf 5623969)
private def node503 : Tree := .fork 5623969 node502 (.leaf 1)
private def node504 : Tree := .fork 7167877 node501 node503
private def node505 : Tree := .fork 10102594 node499 node504
private def node506 : Tree := .fork 3020677 (.leaf 3020677) (.leaf 258721)
private def node507 : Tree := .fork 3020677 (.leaf 1) node506
private def node508 : Tree := .fork 4017091 (.leaf 3995971) (.leaf 4017091)
private def node509 : Tree := .fork 4017091 node508 (.leaf 1)
private def node510 : Tree := .fork 4017091 node507 node509
private def node511 : Tree := .fork 7167877 node501 node501
private def node512 : Tree := .fork 7167877 node510 node511
private def node513 : Tree := .fork 10102594 node505 node512
private def node514 : Tree := .fork 14335753 node495 node513
private def node515 : Tree := .fork 14335753 node469 node514
private def node516 : Tree := .fork 4707889 (.leaf 4707889) (.leaf 1)
private def node517 : Tree := .fork 12058645 (.leaf 4539313) (.leaf 12058645)
private def node518 : Tree := .fork 12058645 node516 node517
private def node519 : Tree := .fork 2587753 (.leaf 2587753) (.leaf 2079001)
private def node520 : Tree := .fork 14335753 (.leaf 5661313) (.leaf 14335753)
private def node521 : Tree := .fork 14335753 node519 node520
private def node522 : Tree := .fork 14335753 node518 node521
private def node523 : Tree := .fork 1987285 (.leaf 1987285) (.leaf 1)
private def node524 : Tree := .fork 7167877 node523 node302
private def node525 : Tree := .fork 2908315 (.leaf 2908315) (.leaf 1)
private def node526 : Tree := .fork 7167877 node525 node302
private def node527 : Tree := .fork 7167877 node524 node526
private def node528 : Tree := .fork 14335753 node522 node527
private def node529 : Tree := .fork 9551821 (.leaf 9551821) (.leaf 3056203)
private def node530 : Tree := .fork 14335753 node529 node196
private def node531 : Tree := .fork 12160141 (.leaf 12160141) (.leaf 1)
private def node532 : Tree := .fork 14335753 node531 node196
private def node533 : Tree := .fork 14335753 node530 node532
private def node534 : Tree := .fork 11776183 (.leaf 11776183) (.leaf 1)
private def node535 : Tree := .fork 11776183 node534 node302
private def node536 : Tree := .fork 13571383 (.leaf 13571383) (.leaf 1)
private def node537 : Tree := .fork 13571383 node536 node302
private def node538 : Tree := .fork 13571383 node535 node537
private def node539 : Tree := .fork 14335753 node533 node538
private def node540 : Tree := .fork 14335753 node528 node539
private def node541 : Tree := .fork 4251013 (.leaf 3738676) (.leaf 4251013)
private def node542 : Tree := .fork 4251013 (.leaf 1) node541
private def node543 : Tree := .fork 3878236 (.leaf 1) (.leaf 3878236)
private def node544 : Tree := .fork 3878236 node543 (.leaf 1)
private def node545 : Tree := .fork 4251013 node542 node544
private def node546 : Tree := .fork 6398647 (.leaf 6398647) (.leaf 1)
private def node547 : Tree := .fork 6398647 (.leaf 1) node546
private def node548 : Tree := .fork 7167877 (.leaf 1) node302
private def node549 : Tree := .fork 7167877 node547 node548
private def node550 : Tree := .fork 7167877 node545 node549
private def node551 : Tree := .fork 3542569 (.leaf 3542569) (.leaf 1)
private def node552 : Tree := .fork 3542569 (.leaf 1) node551
private def node553 : Tree := .fork 3542569 node552 (.leaf 1)
private def node554 : Tree := .fork 1732993 (.leaf 1732993) (.leaf 1)
private def node555 : Tree := .fork 7167877 node554 node302
private def node556 : Tree := .fork 7167877 node555 node548
private def node557 : Tree := .fork 7167877 node553 node556
private def node558 : Tree := .fork 7167877 node550 node557
private def node559 : Tree := .fork 14335753 node540 node558
private def node560 : Tree := .fork 11000113 (.leaf 11000113) (.leaf 8829265)
private def node561 : Tree := .fork 14335753 (.leaf 11275057) (.leaf 14335753)
private def node562 : Tree := .fork 14335753 node560 node561
private def node563 : Tree := .fork 12470593 (.leaf 12470593) (.leaf 8829265)
private def node564 : Tree := .fork 14335753 (.leaf 12397057) (.leaf 14335753)
private def node565 : Tree := .fork 14335753 node563 node564
private def node566 : Tree := .fork 14335753 node562 node565
private def node567 : Tree := .fork 11098861 (.leaf 11098861) (.leaf 9111577)
private def node568 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 7167877)
private def node569 : Tree := .fork 14335753 node567 node568
private def node570 : Tree := .fork 14335753 node569 node569
private def node571 : Tree := .fork 14335753 node566 node570
private def node572 : Tree := .fork 13307473 (.leaf 8965741) (.leaf 13307473)
private def node573 : Tree := .fork 14335753 node572 (.leaf 14335753)
private def node574 : Tree := .fork 14335753 node485 (.leaf 14335753)
private def node575 : Tree := .fork 14335753 node573 node574
private def node576 : Tree := .fork 14335753 (.leaf 7046461) (.leaf 14335753)
private def node577 : Tree := .fork 11418553 (.leaf 11418553) (.leaf 7167877)
private def node578 : Tree := .fork 14335753 node576 node577
private def node579 : Tree := .fork 14335753 (.leaf 8662141) (.leaf 14335753)
private def node580 : Tree := .fork 11640313 (.leaf 11640313) (.leaf 7167877)
private def node581 : Tree := .fork 14335753 node579 node580
private def node582 : Tree := .fork 14335753 node578 node581
private def node583 : Tree := .fork 14335753 node575 node582
private def node584 : Tree := .fork 14335753 node571 node583
private def node585 : Tree := .fork 1682509 (.leaf 1) (.leaf 1682509)
private def node586 : Tree := .fork 1682509 (.leaf 1) node585
private def node587 : Tree := .fork 1682509 (.leaf 1) node586
private def node588 : Tree := .fork 7167877 (.leaf 1) node500
private def node589 : Tree := .fork 7167877 node588 node588
private def node590 : Tree := .fork 7167877 node587 node589
private def node591 : Tree := .fork 2981221 (.leaf 1) (.leaf 2981221)
private def node592 : Tree := .fork 2981221 node591 (.leaf 1)
private def node593 : Tree := .fork 2981221 (.leaf 1) node592
private def node594 : Tree := .fork 7167877 node593 node589
private def node595 : Tree := .fork 7167877 node590 node594
private def node596 : Tree := .fork 14335753 node584 node595
private def node597 : Tree := .fork 14335753 node559 node596
private def node598 : Tree := .fork 14335753 node515 node597
private def node599 : Tree := .fork 14335753 node457 node495
private def node600 : Tree := .fork 14335753 node468 node513
private def node601 : Tree := .fork 14335753 node599 node600
private def node602 : Tree := .fork 14335753 node540 node584
private def node603 : Tree := .fork 7167877 node558 node595
private def node604 : Tree := .fork 14335753 node602 node603
private def node605 : Tree := .fork 14335753 node601 node604
private def node606 : Tree := .fork 3680737 (.leaf 0) (.leaf 3680737)
private def node607 : Tree := .fork 3680737 (.leaf 0) node606
private def node608 : Tree := .fork 6181345 (.leaf 6181345) (.leaf 4831201)
private def node609 : Tree := .fork 3593041 (.leaf 3593041) (.leaf 3068425)
private def node610 : Tree := .fork 6181345 node608 node609
private def node611 : Tree := .fork 6181345 node607 node610
private def node612 : Tree := .fork 6181345 (.leaf 6181345) (.leaf 3593041)
private def node613 : Tree := .fork 4831201 (.leaf 4831201) (.leaf 3068425)
private def node614 : Tree := .fork 6181345 node612 node613
private def node615 : Tree := .fork 6181345 node614 (.leaf 1)
private def node616 : Tree := .fork 6181345 node611 node615
private def node617 : Tree := .fork 4389097 (.leaf 4389097) (.leaf 1)
private def node618 : Tree := .fork 4389097 node617 (.leaf 1)
private def node619 : Tree := .fork 6564961 (.leaf 6564961) (.leaf 1)
private def node620 : Tree := .fork 6564961 node619 (.leaf 1)
private def node621 : Tree := .fork 6564961 node618 node620
private def node622 : Tree := .fork 6564961 node620 (.leaf 1)
private def node623 : Tree := .fork 6564961 node621 node622
private def node624 : Tree := .fork 6564961 node616 node623
private def node625 : Tree := .fork 3545521 (.leaf 0) (.leaf 3545521)
private def node626 : Tree := .fork 3294721 (.leaf 3294721) (.leaf 1)
private def node627 : Tree := .fork 3545521 node625 node626
private def node628 : Tree := .fork 1865161 (.leaf 1) (.leaf 1865161)
private def node629 : Tree := .fork 1865161 node628 (.leaf 1)
private def node630 : Tree := .fork 3545521 node627 node629
private def node631 : Tree := .fork 3587839 (.leaf 3516481) (.leaf 3587839)
private def node632 : Tree := .fork 3587839 node631 (.leaf 1)
private def node633 : Tree := .fork 3587839 node632 (.leaf 1)
private def node634 : Tree := .fork 3587839 node630 node633
private def node635 : Tree := .fork 2440171 (.leaf 2440171) (.leaf 1)
private def node636 : Tree := .fork 8268481 (.leaf 1) (.leaf 8268481)
private def node637 : Tree := .fork 8268481 node635 node636
private def node638 : Tree := .fork 1821433 (.leaf 1) (.leaf 1821433)
private def node639 : Tree := .fork 1821433 (.leaf 1) node638
private def node640 : Tree := .fork 8268481 node637 node639
private def node641 : Tree := .fork 8268481 node640 (.leaf 1)
private def node642 : Tree := .fork 8268481 node634 node641
private def node643 : Tree := .fork 8268481 node624 node642
private def node644 : Tree := .fork 3294721 (.leaf 0) (.leaf 3294721)
private def node645 : Tree := .fork 3545521 (.leaf 3545521) (.leaf 1)
private def node646 : Tree := .fork 3545521 node644 node645
private def node647 : Tree := .fork 3516481 (.leaf 3516481) (.leaf 1)
private def node648 : Tree := .fork 3587839 (.leaf 3587839) (.leaf 1)
private def node649 : Tree := .fork 3587839 node647 node648
private def node650 : Tree := .fork 3587839 node646 node649
private def node651 : Tree := .fork 1865161 (.leaf 1865161) (.leaf 1)
private def node652 : Tree := .fork 1865161 (.leaf 1) node651
private def node653 : Tree := .fork 1865161 node652 (.leaf 1)
private def node654 : Tree := .fork 3587839 node650 node653
private def node655 : Tree := .fork 8268481 node637 (.leaf 1)
private def node656 : Tree := .fork 1821433 node639 (.leaf 1)
private def node657 : Tree := .fork 8268481 node655 node656
private def node658 : Tree := .fork 8268481 node654 node657
private def node659 : Tree := .fork 6409921 (.leaf 6409921) (.leaf 2630785)
private def node660 : Tree := .fork 2630785 (.leaf 2630785) (.leaf 1)
private def node661 : Tree := .fork 6409921 node659 node660
private def node662 : Tree := .fork 6409921 node661 (.leaf 1)
private def node663 : Tree := .fork 6409921 node662 (.leaf 1)
private def node664 : Tree := .fork 7560883 (.leaf 1) (.leaf 7560883)
private def node665 : Tree := .fork 7560883 (.leaf 7560883) (.leaf 1)
private def node666 : Tree := .fork 7560883 node664 node665
private def node667 : Tree := .fork 7560883 node666 (.leaf 1)
private def node668 : Tree := .fork 7560883 node667 (.leaf 1)
private def node669 : Tree := .fork 7560883 node663 node668
private def node670 : Tree := .fork 8268481 node658 node669
private def node671 : Tree := .fork 8268481 node643 node670
private def node672 : Tree := .fork 4326961 (.leaf 1) (.leaf 4326961)
private def node673 : Tree := .fork 4326961 (.leaf 1) node672
private def node674 : Tree := .fork 3853333 (.leaf 2749435) (.leaf 3853333)
private def node675 : Tree := .fork 3853333 node674 (.leaf 1)
private def node676 : Tree := .fork 4326961 node673 node675
private def node677 : Tree := .fork 2749435 (.leaf 2749435) (.leaf 1)
private def node678 : Tree := .fork 3853333 (.leaf 3853333) (.leaf 1)
private def node679 : Tree := .fork 3853333 node677 node678
private def node680 : Tree := .fork 3853333 node679 (.leaf 1)
private def node681 : Tree := .fork 4326961 node676 node680
private def node682 : Tree := .fork 5780059 (.leaf 5780059) (.leaf 1)
private def node683 : Tree := .fork 5780059 node682 (.leaf 1)
private def node684 : Tree := .fork 2574748 (.leaf 2574748) (.leaf 1)
private def node685 : Tree := .fork 2574748 node684 (.leaf 1)
private def node686 : Tree := .fork 5780059 node683 node685
private def node687 : Tree := .fork 2574748 node685 (.leaf 1)
private def node688 : Tree := .fork 5780059 node686 node687
private def node689 : Tree := .fork 5780059 node681 node688
private def node690 : Tree := .fork 3853333 (.leaf 1) (.leaf 3853333)
private def node691 : Tree := .fork 3853333 node690 (.leaf 1)
private def node692 : Tree := .fork 3853333 (.leaf 1) node691
private def node693 : Tree := .fork 4887817 (.leaf 4887817) (.leaf 1)
private def node694 : Tree := .fork 4887817 node693 (.leaf 1)
private def node695 : Tree := .fork 5673613 (.leaf 764371) (.leaf 5673613)
private def node696 : Tree := .fork 5673613 node695 (.leaf 1)
private def node697 : Tree := .fork 5673613 node694 node696
private def node698 : Tree := .fork 5673613 node692 node697
private def node699 : Tree := .fork 5278465 (.leaf 5278465) (.leaf 1)
private def node700 : Tree := .fork 5278465 node699 (.leaf 1)
private def node701 : Tree := .fork 5278465 node700 (.leaf 1)
private def node702 : Tree := .fork 5278465 node701 (.leaf 1)
private def node703 : Tree := .fork 5673613 node698 node702
private def node704 : Tree := .fork 5780059 node689 node703
private def node705 : Tree := .fork 4887817 (.leaf 1) node694
private def node706 : Tree := .fork 3853333 (.leaf 1) node678
private def node707 : Tree := .fork 764371 (.leaf 764371) (.leaf 1)
private def node708 : Tree := .fork 5673613 (.leaf 5673613) (.leaf 1)
private def node709 : Tree := .fork 5673613 node707 node708
private def node710 : Tree := .fork 5673613 node706 node709
private def node711 : Tree := .fork 5673613 node705 node710
private def node712 : Tree := .fork 5673613 node711 node702
private def node713 : Tree := .fork 5333077 (.leaf 1) (.leaf 5333077)
private def node714 : Tree := .fork 5333077 (.leaf 5333077) (.leaf 1)
private def node715 : Tree := .fork 5333077 node713 node714
private def node716 : Tree := .fork 5333077 node715 (.leaf 1)
private def node717 : Tree := .fork 5333077 node716 (.leaf 1)
private def node718 : Tree := .fork 5333077 (.leaf 1) node717
private def node719 : Tree := .fork 5673613 node712 node718
private def node720 : Tree := .fork 5780059 node704 node719
private def node721 : Tree := .fork 8268481 node671 node720
private def node722 : Tree := .fork 8796025 (.leaf 8796025) (.leaf 4518226)
private def node723 : Tree := .fork 8796025 (.leaf 0) node722
private def node724 : Tree := .fork 10063423 (.leaf 10063423) (.leaf 4467559)
private def node725 : Tree := .fork 1728493 (.leaf 1728493) (.leaf 1)
private def node726 : Tree := .fork 10063423 node724 node725
private def node727 : Tree := .fork 10063423 node723 node726
private def node728 : Tree := .fork 2857669 (.leaf 0) (.leaf 2857669)
private def node729 : Tree := .fork 2125909 (.leaf 2125909) (.leaf 1)
private def node730 : Tree := .fork 2857669 node728 node729
private def node731 : Tree := .fork 1104889 (.leaf 1) (.leaf 1104889)
private def node732 : Tree := .fork 12309001 (.leaf 12309001) (.leaf 1)
private def node733 : Tree := .fork 12309001 node731 node732
private def node734 : Tree := .fork 12309001 node730 node733
private def node735 : Tree := .fork 12309001 node727 node734
private def node736 : Tree := .fork 1762357 (.leaf 0) (.leaf 1762357)
private def node737 : Tree := .fork 9796441 (.leaf 9796441) (.leaf 3060697)
private def node738 : Tree := .fork 9796441 node736 node737
private def node739 : Tree := .fork 9796441 node738 node461
private def node740 : Tree := .fork 2319109 (.leaf 2319109) (.leaf 1)
private def node741 : Tree := .fork 2277109 (.leaf 2277109) (.leaf 1)
private def node742 : Tree := .fork 2319109 node740 node741
private def node743 : Tree := .fork 10911121 (.leaf 10911121) (.leaf 1)
private def node744 : Tree := .fork 6875665 (.leaf 1) (.leaf 6875665)
private def node745 : Tree := .fork 10911121 node743 node744
private def node746 : Tree := .fork 10911121 node742 node745
private def node747 : Tree := .fork 10911121 node739 node746
private def node748 : Tree := .fork 12309001 node735 node747
private def node749 : Tree := .fork 1229197 (.leaf 0) (.leaf 1229197)
private def node750 : Tree := .fork 7977313 (.leaf 7977313) (.leaf 1)
private def node751 : Tree := .fork 7977313 node749 node750
private def node752 : Tree := .fork 12481663 (.leaf 11895583) (.leaf 12481663)
private def node753 : Tree := .fork 2981173 (.leaf 2981173) (.leaf 624361)
private def node754 : Tree := .fork 12481663 node752 node753
private def node755 : Tree := .fork 12481663 node751 node754
private def node756 : Tree := .fork 7488073 (.leaf 7488073) (.leaf 1)
private def node757 : Tree := .fork 1869733 (.leaf 1869733) (.leaf 1)
private def node758 : Tree := .fork 1869733 (.leaf 1) node757
private def node759 : Tree := .fork 7488073 node756 node758
private def node760 : Tree := .fork 12481663 node755 node759
private def node761 : Tree := .fork 3962917 (.leaf 3962917) (.leaf 1)
private def node762 : Tree := .fork 1938697 (.leaf 1) (.leaf 1938697)
private def node763 : Tree := .fork 3962917 node761 node762
private def node764 : Tree := .fork 7167877 node763 node461
private def node765 : Tree := .fork 4251013 (.leaf 4251013) (.leaf 1)
private def node766 : Tree := .fork 4251013 (.leaf 1) node765
private def node767 : Tree := .fork 4251013 (.leaf 1) node766
private def node768 : Tree := .fork 7167877 node764 node767
private def node769 : Tree := .fork 12481663 node760 node768
private def node770 : Tree := .fork 12481663 node748 node769
private def node771 : Tree := .fork 10494001 (.leaf 9627865) (.leaf 10494001)
private def node772 : Tree := .fork 1196581 (.leaf 1196581) (.leaf 1)
private def node773 : Tree := .fork 10494001 node771 node772
private def node774 : Tree := .fork 2384458 (.leaf 2384458) (.leaf 1)
private def node775 : Tree := .fork 2384458 node774 (.leaf 1)
private def node776 : Tree := .fork 10494001 node773 node775
private def node777 : Tree := .fork 3335641 (.leaf 3335641) (.leaf 99745)
private def node778 : Tree := .fork 3236893 (.leaf 3236893) (.leaf 1)
private def node779 : Tree := .fork 3335641 node777 node778
private def node780 : Tree := .fork 3335641 node779 (.leaf 1)
private def node781 : Tree := .fork 10494001 node776 node780
private def node782 : Tree := .fork 1658098 (.leaf 1658098) (.leaf 1)
private def node783 : Tree := .fork 769231 (.leaf 769231) (.leaf 1)
private def node784 : Tree := .fork 1658098 node782 node783
private def node785 : Tree := .fork 1658098 (.leaf 1) node784
private def node786 : Tree := .fork 7604305 (.leaf 7604305) (.leaf 1)
private def node787 : Tree := .fork 7604305 node786 (.leaf 1)
private def node788 : Tree := .fork 7604305 (.leaf 1) node787
private def node789 : Tree := .fork 7604305 node785 node788
private def node790 : Tree := .fork 10494001 node781 node789
private def node791 : Tree := .fork 11748001 (.leaf 11748001) (.leaf 7960105)
private def node792 : Tree := .fork 11748001 node791 (.leaf 1)
private def node793 : Tree := .fork 6813865 (.leaf 6813865) (.leaf 1)
private def node794 : Tree := .fork 6813865 node793 (.leaf 1)
private def node795 : Tree := .fork 11748001 node792 node794
private def node796 : Tree := .fork 5506489 (.leaf 1) (.leaf 5506489)
private def node797 : Tree := .fork 5224177 (.leaf 3236893) (.leaf 5224177)
private def node798 : Tree := .fork 5506489 node796 node797
private def node799 : Tree := .fork 5506489 node798 (.leaf 1)
private def node800 : Tree := .fork 11748001 node795 node799
private def node801 : Tree := .fork 8674441 (.leaf 8674441) (.leaf 1)
private def node802 : Tree := .fork 8674441 node801 (.leaf 1)
private def node803 : Tree := .fork 8674441 node802 node794
private def node804 : Tree := .fork 6152305 (.leaf 6152305) (.leaf 1)
private def node805 : Tree := .fork 6152305 node804 (.leaf 1)
private def node806 : Tree := .fork 6152305 (.leaf 1) node805
private def node807 : Tree := .fork 8674441 node803 node806
private def node808 : Tree := .fork 11748001 node800 node807
private def node809 : Tree := .fork 11748001 node790 node808
private def node810 : Tree := .fork 12481663 node770 node809
private def node811 : Tree := .fork 7161055 (.leaf 6440335) (.leaf 7161055)
private def node812 : Tree := .fork 7161055 node811 (.leaf 1)
private def node813 : Tree := .fork 6612487 (.leaf 6612487) (.leaf 1)
private def node814 : Tree := .fork 6612487 node813 (.leaf 1)
private def node815 : Tree := .fork 7161055 node812 node814
private def node816 : Tree := .fork 253819 (.leaf 253819) (.leaf 1)
private def node817 : Tree := .fork 4986139 (.leaf 4986139) node816
private def node818 : Tree := .fork 5874787 (.leaf 5874787) (.leaf 1)
private def node819 : Tree := .fork 5874787 node818 (.leaf 1)
private def node820 : Tree := .fork 5874787 node817 node819
private def node821 : Tree := .fork 7161055 node815 node820
private def node822 : Tree := .fork 7656277 (.leaf 7167877) (.leaf 7656277)
private def node823 : Tree := .fork 2782561 (.leaf 1) (.leaf 2782561)
private def node824 : Tree := .fork 7656277 node822 node823
private def node825 : Tree := .fork 7656277 node461 node824
private def node826 : Tree := .fork 8576035 (.leaf 8576035) (.leaf 1)
private def node827 : Tree := .fork 8576035 node826 (.leaf 1)
private def node828 : Tree := .fork 8576035 node827 (.leaf 1)
private def node829 : Tree := .fork 8576035 node825 node828
private def node830 : Tree := .fork 8576035 node821 node829
private def node831 : Tree := .fork 2582203 (.leaf 1) (.leaf 2582203)
private def node832 : Tree := .fork 2502985 (.leaf 2502985) (.leaf 1)
private def node833 : Tree := .fork 2582203 node831 node832
private def node834 : Tree := .fork 2582203 node833 (.leaf 1)
private def node835 : Tree := .fork 5238205 (.leaf 1) (.leaf 5238205)
private def node836 : Tree := .fork 5238205 node835 (.leaf 1)
private def node837 : Tree := .fork 5238205 (.leaf 1) node836
private def node838 : Tree := .fork 5238205 node834 node837
private def node839 : Tree := .fork 476521 (.leaf 1) (.leaf 476521)
private def node840 : Tree := .fork 476521 node839 (.leaf 1)
private def node841 : Tree := .fork 476521 node840 (.leaf 1)
private def node842 : Tree := .fork 7167877 node462 node841
private def node843 : Tree := .fork 7167877 node838 node842
private def node844 : Tree := .fork 8576035 node830 node843
private def node845 : Tree := .fork 4783933 (.leaf 4783933) (.leaf 1)
private def node846 : Tree := .fork 4783933 node845 (.leaf 1)
private def node847 : Tree := .fork 4783933 node846 (.leaf 1)
private def node848 : Tree := .fork 1028281 (.leaf 1) (.leaf 1028281)
private def node849 : Tree := .fork 1028281 node848 (.leaf 1)
private def node850 : Tree := .fork 4823941 (.leaf 1) (.leaf 4823941)
private def node851 : Tree := .fork 4823941 node850 (.leaf 1)
private def node852 : Tree := .fork 4823941 node849 node851
private def node853 : Tree := .fork 4823941 node847 node852
private def node854 : Tree := .fork 2277733 (.leaf 2277733) (.leaf 1)
private def node855 : Tree := .fork 2277733 node854 (.leaf 1)
private def node856 : Tree := .fork 2277733 (.leaf 1) node855
private def node857 : Tree := .fork 2277733 node856 (.leaf 1)
private def node858 : Tree := .fork 4823941 node853 node857
private def node859 : Tree := .fork 2120581 (.leaf 2120581) (.leaf 1)
private def node860 : Tree := .fork 2120581 node859 (.leaf 1)
private def node861 : Tree := .fork 2120581 (.leaf 1) node860
private def node862 : Tree := .fork 2120581 (.leaf 1) node861
private def node863 : Tree := .fork 2695441 (.leaf 1) (.leaf 2695441)
private def node864 : Tree := .fork 2695441 (.leaf 1) node863
private def node865 : Tree := .fork 5360593 (.leaf 5360593) (.leaf 1)
private def node866 : Tree := .fork 5360593 node865 (.leaf 1)
private def node867 : Tree := .fork 5360593 node864 node866
private def node868 : Tree := .fork 5360593 node867 (.leaf 1)
private def node869 : Tree := .fork 5360593 node862 node868
private def node870 : Tree := .fork 5360593 node858 node869
private def node871 : Tree := .fork 8576035 node844 node870
private def node872 : Tree := .fork 12481663 node810 node871
private def node873 : Tree := .fork 8796025 node723 node730
private def node874 : Tree := .fork 12309001 node726 node733
private def node875 : Tree := .fork 12309001 node873 node874
private def node876 : Tree := .fork 9796441 node738 node742
private def node877 : Tree := .fork 10911121 node461 node745
private def node878 : Tree := .fork 10911121 node876 node877
private def node879 : Tree := .fork 12309001 node875 node878
private def node880 : Tree := .fork 7977313 node751 node756
private def node881 : Tree := .fork 12481663 node754 node758
private def node882 : Tree := .fork 12481663 node880 node881
private def node883 : Tree := .fork 3962917 node763 (.leaf 1)
private def node884 : Tree := .fork 7167877 node461 node766
private def node885 : Tree := .fork 7167877 node883 node884
private def node886 : Tree := .fork 12481663 node882 node885
private def node887 : Tree := .fork 12481663 node879 node886
private def node888 : Tree := .fork 10494001 node773 node779
private def node889 : Tree := .fork 2384458 node775 (.leaf 1)
private def node890 : Tree := .fork 10494001 node888 node889
private def node891 : Tree := .fork 7604305 node784 node787
private def node892 : Tree := .fork 7604305 (.leaf 1) node891
private def node893 : Tree := .fork 10494001 node890 node892
private def node894 : Tree := .fork 11748001 node792 node798
private def node895 : Tree := .fork 6813865 node794 (.leaf 1)
private def node896 : Tree := .fork 11748001 node894 node895
private def node897 : Tree := .fork 8674441 node802 (.leaf 1)
private def node898 : Tree := .fork 6813865 node794 node805
private def node899 : Tree := .fork 8674441 node897 node898
private def node900 : Tree := .fork 11748001 node896 node899
private def node901 : Tree := .fork 11748001 node893 node900
private def node902 : Tree := .fork 12481663 node887 node901
private def node903 : Tree := .fork 7161055 node812 node817
private def node904 : Tree := .fork 6612487 node814 node819
private def node905 : Tree := .fork 7161055 node903 node904
private def node906 : Tree := .fork 8576035 node461 node827
private def node907 : Tree := .fork 7656277 node824 (.leaf 1)
private def node908 : Tree := .fork 8576035 node906 node907
private def node909 : Tree := .fork 8576035 node905 node908
private def node910 : Tree := .fork 7167877 node461 node840
private def node911 : Tree := .fork 7167877 node461 (.leaf 1)
private def node912 : Tree := .fork 7167877 node910 node911
private def node913 : Tree := .fork 7167877 node838 node912
private def node914 : Tree := .fork 8576035 node909 node913
private def node915 : Tree := .fork 4783933 node846 node849
private def node916 : Tree := .fork 4823941 (.leaf 1) node851
private def node917 : Tree := .fork 4823941 node915 node916
private def node918 : Tree := .fork 2277733 node855 (.leaf 1)
private def node919 : Tree := .fork 2277733 (.leaf 1) node918
private def node920 : Tree := .fork 4823941 node917 node919
private def node921 : Tree := .fork 2695441 node864 (.leaf 1)
private def node922 : Tree := .fork 5360593 node866 (.leaf 1)
private def node923 : Tree := .fork 5360593 node921 node922
private def node924 : Tree := .fork 5360593 node862 node923
private def node925 : Tree := .fork 5360593 node920 node924
private def node926 : Tree := .fork 8576035 node914 node925
private def node927 : Tree := .fork 12481663 node902 node926
private def node928 : Tree := .fork 1735957 (.leaf 0) (.leaf 1735957)
private def node929 : Tree := .fork 1735957 (.leaf 0) node928
private def node930 : Tree := .fork 5327509 (.leaf 0) (.leaf 5327509)
private def node931 : Tree := .fork 9811837 (.leaf 9811837) (.leaf 1)
private def node932 : Tree := .fork 9811837 node930 node931
private def node933 : Tree := .fork 9811837 node929 node932
private def node934 : Tree := .fork 10644205 (.leaf 10644205) (.leaf 1)
private def node935 : Tree := .fork 5406745 (.leaf 3841753) (.leaf 5406745)
private def node936 : Tree := .fork 10644205 node934 node935
private def node937 : Tree := .fork 10267849 (.leaf 10267849) (.leaf 2158291)
private def node938 : Tree := .fork 4296649 (.leaf 4296649) (.leaf 1)
private def node939 : Tree := .fork 10267849 node937 node938
private def node940 : Tree := .fork 10644205 node936 node939
private def node941 : Tree := .fork 10644205 node933 node940
private def node942 : Tree := .fork 7174699 (.leaf 7174699) (.leaf 1)
private def node943 : Tree := .fork 7174699 (.leaf 7167877) node942
private def node944 : Tree := .fork 5004397 (.leaf 4041349) (.leaf 5004397)
private def node945 : Tree := .fork 6281749 (.leaf 6281749) (.leaf 1)
private def node946 : Tree := .fork 6281749 node944 node945
private def node947 : Tree := .fork 7174699 node943 node946
private def node948 : Tree := .fork 664675 (.leaf 664675) (.leaf 1)
private def node949 : Tree := .fork 664675 node948 (.leaf 1)
private def node950 : Tree := .fork 664675 node949 (.leaf 1)
private def node951 : Tree := .fork 7174699 node947 node950
private def node952 : Tree := .fork 10644205 node941 node951
private def node953 : Tree := .fork 10201489 (.leaf 10201489) (.leaf 7167877)
private def node954 : Tree := .fork 10201489 node953 (.leaf 8084473)
private def node955 : Tree := .fork 7868137 (.leaf 7868137) (.leaf 7167877)
private def node956 : Tree := .fork 7868137 node955 (.leaf 1)
private def node957 : Tree := .fork 10201489 node954 node956
private def node958 : Tree := .fork 12188773 (.leaf 1) (.leaf 12188773)
private def node959 : Tree := .fork 12188773 node958 (.leaf 1)
private def node960 : Tree := .fork 12188773 node959 (.leaf 1)
private def node961 : Tree := .fork 12188773 node957 node960
private def node962 : Tree := .fork 6667933 (.leaf 6667933) (.leaf 1)
private def node963 : Tree := .fork 7167877 (.leaf 7167877) node962
private def node964 : Tree := .fork 4645693 (.leaf 4645693) (.leaf 1)
private def node965 : Tree := .fork 7167877 node500 node964
private def node966 : Tree := .fork 7167877 node963 node965
private def node967 : Tree := .fork 1826881 (.leaf 1826881) (.leaf 1)
private def node968 : Tree := .fork 1826881 (.leaf 1) node967
private def node969 : Tree := .fork 2595868 (.leaf 2595868) (.leaf 1)
private def node970 : Tree := .fork 2595868 node969 (.leaf 1)
private def node971 : Tree := .fork 2595868 node968 node970
private def node972 : Tree := .fork 7167877 node966 node971
private def node973 : Tree := .fork 12188773 node961 node972
private def node974 : Tree := .fork 12188773 node952 node973
private def node975 : Tree := .fork 9742129 (.leaf 0) (.leaf 9742129)
private def node976 : Tree := .fork 10254289 (.leaf 10254289) (.leaf 7167877)
private def node977 : Tree := .fork 10254289 node975 node976
private def node978 : Tree := .fork 6847681 (.leaf 3302161) (.leaf 6847681)
private def node979 : Tree := .fork 11704969 (.leaf 11704969) (.leaf 7167877)
private def node980 : Tree := .fork 11704969 node978 node979
private def node981 : Tree := .fork 11704969 node977 node980
private def node982 : Tree := .fork 5888797 (.leaf 5888797) (.leaf 1)
private def node983 : Tree := .fork 5888797 node982 (.leaf 1)
private def node984 : Tree := .fork 5888797 node983 (.leaf 1)
private def node985 : Tree := .fork 11704969 node981 node984
private def node986 : Tree := .fork 302497 (.leaf 1) (.leaf 302497)
private def node987 : Tree := .fork 6691357 (.leaf 1) (.leaf 6691357)
private def node988 : Tree := .fork 6691357 node986 node987
private def node989 : Tree := .fork 7167877 node588 node988
private def node990 : Tree := .fork 4607095 (.leaf 4607095) (.leaf 1)
private def node991 : Tree := .fork 4607095 node990 (.leaf 1)
private def node992 : Tree := .fork 4607095 node991 (.leaf 1)
private def node993 : Tree := .fork 7167877 node989 node992
private def node994 : Tree := .fork 11704969 node985 node993
private def node995 : Tree := .fork 8316529 (.leaf 8316529) (.leaf 1)
private def node996 : Tree := .fork 8316529 node995 node500
private def node997 : Tree := .fork 10378369 node32 node500
private def node998 : Tree := .fork 10378369 node996 node997
private def node999 : Tree := .fork 4725877 (.leaf 1) (.leaf 4725877)
private def node1000 : Tree := .fork 4725877 (.leaf 1) node999
private def node1001 : Tree := .fork 4725877 (.leaf 1) node1000
private def node1002 : Tree := .fork 10378369 node998 node1001
private def node1003 : Tree := .fork 7167877 node500 node500
private def node1004 : Tree := .fork 8861437 (.leaf 8861437) (.leaf 1)
private def node1005 : Tree := .fork 9002677 (.leaf 9002677) (.leaf 7167877)
private def node1006 : Tree := .fork 9002677 node1004 node1005
private def node1007 : Tree := .fork 9002677 node1003 node1006
private def node1008 : Tree := .fork 9002677 node1007 (.leaf 1)
private def node1009 : Tree := .fork 10378369 node1002 node1008
private def node1010 : Tree := .fork 11704969 node994 node1009
private def node1011 : Tree := .fork 12188773 node974 node1010
private def node1012 : Tree := .fork 9817528 (.leaf 9817528) (.leaf 1)
private def node1013 : Tree := .fork 9817528 (.leaf 9817528) node1012
private def node1014 : Tree := .fork 9109039 (.leaf 533356) (.leaf 9109039)
private def node1015 : Tree := .fork 10818088 (.leaf 10818088) (.leaf 1)
private def node1016 : Tree := .fork 10818088 node1014 node1015
private def node1017 : Tree := .fork 10818088 node1013 node1016
private def node1018 : Tree := .fork 6007273 (.leaf 6007273) (.leaf 5224177)
private def node1019 : Tree := .fork 6007273 (.leaf 6007273) node1018
private def node1020 : Tree := .fork 5811913 (.leaf 5513593) (.leaf 5811913)
private def node1021 : Tree := .fork 5352553 (.leaf 5352553) (.leaf 1)
private def node1022 : Tree := .fork 5811913 node1020 node1021
private def node1023 : Tree := .fork 6007273 node1019 node1022
private def node1024 : Tree := .fork 10818088 node1017 node1023
private def node1025 : Tree := .fork 6362653 (.leaf 6362653) (.leaf 1)
private def node1026 : Tree := .fork 6362653 node1025 (.leaf 1)
private def node1027 : Tree := .fork 6362653 node1026 (.leaf 1)
private def node1028 : Tree := .fork 6362653 node1027 (.leaf 1)
private def node1029 : Tree := .fork 10818088 node1024 node1028
private def node1030 : Tree := .fork 1727545 (.leaf 1727545) (.leaf 1)
private def node1031 : Tree := .fork 1727545 node1030 (.leaf 1)
private def node1032 : Tree := .fork 1727545 node68 node1031
private def node1033 : Tree := .fork 766288 (.leaf 766288) (.leaf 1)
private def node1034 : Tree := .fork 766288 node1033 (.leaf 1)
private def node1035 : Tree := .fork 1543909 (.leaf 1) (.leaf 1543909)
private def node1036 : Tree := .fork 1543909 node1035 (.leaf 1)
private def node1037 : Tree := .fork 1543909 node1034 node1036
private def node1038 : Tree := .fork 1727545 node1032 node1037
private def node1039 : Tree := .fork 6482185 (.leaf 6482185) node69
private def node1040 : Tree := .fork 6482185 node1039 (.leaf 1)
private def node1041 : Tree := .fork 6482185 node1040 (.leaf 1)
private def node1042 : Tree := .fork 6482185 node1038 node1041
private def node1043 : Tree := .fork 10818088 node1029 node1042
private def node1044 : Tree := .fork 5370013 (.leaf 5370013) (.leaf 1)
private def node1045 : Tree := .fork 5370013 node1044 (.leaf 1)
private def node1046 : Tree := .fork 5370013 node1045 (.leaf 1)
private def node1047 : Tree := .fork 5370013 node1046 (.leaf 1)
private def node1048 : Tree := .fork 5370013 (.leaf 1) node1047
private def node1049 : Tree := .fork 9375409 (.leaf 9375409) (.leaf 1)
private def node1050 : Tree := .fork 9953569 (.leaf 9953569) (.leaf 1)
private def node1051 : Tree := .fork 9953569 node1050 (.leaf 1)
private def node1052 : Tree := .fork 9953569 node1049 node1051
private def node1053 : Tree := .fork 9953569 node1052 (.leaf 1)
private def node1054 : Tree := .fork 2997061 (.leaf 2997061) (.leaf 1)
private def node1055 : Tree := .fork 2997061 node1054 (.leaf 1)
private def node1056 : Tree := .fork 2523841 (.leaf 2523841) (.leaf 1)
private def node1057 : Tree := .fork 2523841 (.leaf 1) node1056
private def node1058 : Tree := .fork 2997061 node1055 node1057
private def node1059 : Tree := .fork 2997061 node1058 (.leaf 1)
private def node1060 : Tree := .fork 9953569 node1053 node1059
private def node1061 : Tree := .fork 9953569 node1048 node1060
private def node1062 : Tree := .fork 10818088 node1043 node1061
private def node1063 : Tree := .fork 12188773 node1011 node1062
private def node1064 : Tree := .fork 18512158 node31 node41
private def node1065 : Tree := .fork 10378369 node33 node43
private def node1066 : Tree := .fork 18512158 node1064 node1065
private def node1067 : Tree := .fork 20724565 node36 node47
private def node1068 : Tree := .fork 20724565 node1067 node1065
private def node1069 : Tree := .fork 20724565 node1066 node1068
private def node1070 : Tree := .fork 9558085 (.leaf 9558085) (.leaf 5848255)
private def node1071 : Tree := .fork 9558085 (.leaf 0) node1070
private def node1072 : Tree := .fork 1 (.leaf 0) (.leaf 1)
private def node1073 : Tree := .fork 5848255 (.leaf 5848255) (.leaf 1)
private def node1074 : Tree := .fork 5848255 node1072 node1073
private def node1075 : Tree := .fork 9558085 node1071 node1074
private def node1076 : Tree := .fork 12537427 (.leaf 12537427) (.leaf 4396105)
private def node1077 : Tree := .fork 2880037 (.leaf 2880037) (.leaf 1)
private def node1078 : Tree := .fork 12537427 node1076 node1077
private def node1079 : Tree := .fork 32173 (.leaf 1) (.leaf 32173)
private def node1080 : Tree := .fork 32173 node1079 (.leaf 1)
private def node1081 : Tree := .fork 12537427 node1078 node1080
private def node1082 : Tree := .fork 12537427 node1075 node1081
private def node1083 : Tree := .fork 12537427 (.leaf 12537427) (.leaf 1)
private def node1084 : Tree := .fork 12537427 node1083 node1077
private def node1085 : Tree := .fork 4396105 (.leaf 4396105) (.leaf 32173)
private def node1086 : Tree := .fork 4396105 node1085 (.leaf 1)
private def node1087 : Tree := .fork 12537427 node1084 node1086
private def node1088 : Tree := .fork 4157515 (.leaf 1) (.leaf 4157515)
private def node1089 : Tree := .fork 4157515 node1088 (.leaf 1)
private def node1090 : Tree := .fork 4157515 node1089 node95
private def node1091 : Tree := .fork 12537427 node1087 node1090
private def node1092 : Tree := .fork 12537427 node1082 node1091
private def node1093 : Tree := .fork 14335753 node99 node102
private def node1094 : Tree := .fork 9946657 node114 node117
private def node1095 : Tree := .fork 14335753 node1093 node1094
private def node1096 : Tree := .fork 4272331 node106 node109
private def node1097 : Tree := .fork 6774871 node121 node124
private def node1098 : Tree := .fork 6774871 node1096 node1097
private def node1099 : Tree := .fork 14335753 node1095 node1098
private def node1100 : Tree := .fork 5146393 node100 node103
private def node1101 : Tree := .fork 6467617 node115 node118
private def node1102 : Tree := .fork 6467617 node1100 node1101
private def node1103 : Tree := .fork 6019225 node107 node110
private def node1104 : Tree := .fork 6774871 node122 node125
private def node1105 : Tree := .fork 6774871 node1103 node1104
private def node1106 : Tree := .fork 6774871 node1102 node1105
private def node1107 : Tree := .fork 14335753 node1099 node1106
private def node1108 : Tree := .fork 13867288 node130 node133
private def node1109 : Tree := .fork 12608209 node145 node147
private def node1110 : Tree := .fork 13867288 node1108 node1109
private def node1111 : Tree := .fork 14335753 node137 node140
private def node1112 : Tree := .fork 13711393 node151 node154
private def node1113 : Tree := .fork 14335753 node1111 node1112
private def node1114 : Tree := .fork 14335753 node1110 node1113
private def node1115 : Tree := .fork 14335753 node131 node134
private def node1116 : Tree := .fork 14335753 (.leaf 14335753) node148
private def node1117 : Tree := .fork 14335753 node1115 node1116
private def node1118 : Tree := .fork 12255433 node138 node141
private def node1119 : Tree := .fork 14335753 node152 node155
private def node1120 : Tree := .fork 14335753 node1118 node1119
private def node1121 : Tree := .fork 14335753 node1117 node1120
private def node1122 : Tree := .fork 14335753 node1114 node1121
private def node1123 : Tree := .fork 14335753 node1107 node1122
private def node1124 : Tree := .fork 14335753 node208 node211
private def node1125 : Tree := .fork 14335753 node223 node225
private def node1126 : Tree := .fork 14335753 node1124 node1125
private def node1127 : Tree := .fork 7667821 node215 node218
private def node1128 : Tree := .fork 9690061 node229 (.leaf 1)
private def node1129 : Tree := .fork 9690061 node1127 node1128
private def node1130 : Tree := .fork 14335753 node1126 node1129
private def node1131 : Tree := .fork 7667821 node209 node212
private def node1132 : Tree := .fork 14335753 node196 node226
private def node1133 : Tree := .fork 14335753 node1131 node1132
private def node1134 : Tree := .fork 6978289 node216 node219
private def node1135 : Tree := .fork 9097549 node230 (.leaf 1)
private def node1136 : Tree := .fork 9097549 node1134 node1135
private def node1137 : Tree := .fork 14335753 node1133 node1136
private def node1138 : Tree := .fork 14335753 node1130 node1137
private def node1139 : Tree := .fork 14335753 node235 node237
private def node1140 : Tree := .fork 14335753 node248 node251
private def node1141 : Tree := .fork 14335753 node1139 node1140
private def node1142 : Tree := .fork 13271086 node241 node244
private def node1143 : Tree := .fork 13020616 node255 node257
private def node1144 : Tree := .fork 13271086 node1142 node1143
private def node1145 : Tree := .fork 14335753 node1141 node1144
private def node1146 : Tree := .fork 12508873 node235 node238
private def node1147 : Tree := .fork 14335753 node249 node252
private def node1148 : Tree := .fork 14335753 node1146 node1147
private def node1149 : Tree := .fork 14335753 node242 (.leaf 14335753)
private def node1150 : Tree := .fork 14335753 node1149 (.leaf 14335753)
private def node1151 : Tree := .fork 14335753 node1148 node1150
private def node1152 : Tree := .fork 14335753 node1145 node1151
private def node1153 : Tree := .fork 14335753 node1138 node1152
private def node1154 : Tree := .fork 14335753 node1123 node1153
private def node1155 : Tree := .fork 14335753 node161 node164
private def node1156 : Tree := .fork 14335753 node175 node178
private def node1157 : Tree := .fork 14335753 node1155 node1156
private def node1158 : Tree := .fork 14335753 node168 node170
private def node1159 : Tree := .fork 10457518 node182 node185
private def node1160 : Tree := .fork 14335753 node1158 node1159
private def node1161 : Tree := .fork 14335753 node1157 node1160
private def node1162 : Tree := .fork 14335753 node162 node165
private def node1163 : Tree := .fork 14335753 node176 node179
private def node1164 : Tree := .fork 14335753 node1162 node1163
private def node1165 : Tree := .fork 7460089 (.leaf 4960345) node171
private def node1166 : Tree := .fork 12514321 node183 node186
private def node1167 : Tree := .fork 12514321 node1165 node1166
private def node1168 : Tree := .fork 14335753 node1164 node1167
private def node1169 : Tree := .fork 14335753 node1161 node1168
private def node1170 : Tree := .fork 14335753 node191 (.leaf 14335753)
private def node1171 : Tree := .fork 14335753 node200 (.leaf 14335753)
private def node1172 : Tree := .fork 14335753 node1170 node1171
private def node1173 : Tree := .fork 14335753 (.leaf 14335753) node195
private def node1174 : Tree := .fork 14335753 node1173 node1173
private def node1175 : Tree := .fork 14335753 node1172 node1174
private def node1176 : Tree := .fork 14335753 node192 (.leaf 14335753)
private def node1177 : Tree := .fork 14335753 node201 (.leaf 14335753)
private def node1178 : Tree := .fork 14335753 node1176 node1177
private def node1179 : Tree := .fork 14335753 (.leaf 14335753) node196
private def node1180 : Tree := .fork 14335753 node1179 node1179
private def node1181 : Tree := .fork 14335753 node1178 node1180
private def node1182 : Tree := .fork 14335753 node1175 node1181
private def node1183 : Tree := .fork 14335753 node1169 node1182
private def node1184 : Tree := .fork 14335753 (.leaf 1) node263
private def node1185 : Tree := .fork 14335753 node275 node278
private def node1186 : Tree := .fork 14335753 node1184 node1185
private def node1187 : Tree := .fork 14335753 node267 node270
private def node1188 : Tree := .fork 14335753 (.leaf 14335753) node284
private def node1189 : Tree := .fork 14335753 node1187 node1188
private def node1190 : Tree := .fork 14335753 node1186 node1189
private def node1191 : Tree := .fork 14077033 (.leaf 7853569) node264
private def node1192 : Tree := .fork 14335753 node276 node279
private def node1193 : Tree := .fork 14335753 node1191 node1192
private def node1194 : Tree := .fork 14335753 node268 node271
private def node1195 : Tree := .fork 14335753 node282 node285
private def node1196 : Tree := .fork 14335753 node1194 node1195
private def node1197 : Tree := .fork 14335753 node1193 node1196
private def node1198 : Tree := .fork 14335753 node1190 node1197
private def node1199 : Tree := .fork 14335753 node195 node290
private def node1200 : Tree := .fork 14335753 node195 (.leaf 14335753)
private def node1201 : Tree := .fork 14335753 node1199 node1200
private def node1202 : Tree := .fork 14335753 node290 node195
private def node1203 : Tree := .fork 14335753 node1202 node1173
private def node1204 : Tree := .fork 14335753 node1201 node1203
private def node1205 : Tree := .fork 14335753 node196 (.leaf 14335753)
private def node1206 : Tree := .fork 14335753 node1205 node1205
private def node1207 : Tree := .fork 14335753 node1206 node1180
private def node1208 : Tree := .fork 14335753 node1204 node1207
private def node1209 : Tree := .fork 14335753 node1198 node1208
private def node1210 : Tree := .fork 14335753 node1183 node1209
private def node1211 : Tree := .fork 14335753 node1154 node1210
private def node1212 : Tree := .fork 14335753 node469 node559
private def node1213 : Tree := .fork 14335753 node514 node596
private def node1214 : Tree := .fork 14335753 node1212 node1213
private def node1215 : Tree := .fork 14335753 node309 node328
private def node1216 : Tree := .fork 8460967 node314 node336
private def node1217 : Tree := .fork 14335753 node1215 node1216
private def node1218 : Tree := .fork 14335753 node386 node400
private def node1219 : Tree := .fork 7397713 node390 node404
private def node1220 : Tree := .fork 14335753 node1218 node1219
private def node1221 : Tree := .fork 14335753 node1217 node1220
private def node1222 : Tree := .fork 14335753 node351 node368
private def node1223 : Tree := .fork 8460967 node356 node373
private def node1224 : Tree := .fork 14335753 node1222 node1223
private def node1225 : Tree := .fork 14335753 node416 node424
private def node1226 : Tree := .fork 3466321 node420 (.leaf 1)
private def node1227 : Tree := .fork 14335753 node1225 node1226
private def node1228 : Tree := .fork 14335753 node1224 node1227
private def node1229 : Tree := .fork 14335753 node1221 node1228
private def node1230 : Tree := .fork 8154409 (.leaf 0) (.leaf 8154409)
private def node1231 : Tree := .fork 5539729 (.leaf 5539729) (.leaf 2841961)
private def node1232 : Tree := .fork 8154409 node1230 node1231
private def node1233 : Tree := .fork 3691549 (.leaf 3691549) (.leaf 474865)
private def node1234 : Tree := .fork 10747915 (.leaf 6321049) (.leaf 10747915)
private def node1235 : Tree := .fork 10747915 node1233 node1234
private def node1236 : Tree := .fork 10747915 node1232 node1235
private def node1237 : Tree := .fork 11586319 (.leaf 9817747) (.leaf 11586319)
private def node1238 : Tree := .fork 13062787 node1237 node445
private def node1239 : Tree := .fork 13671079 (.leaf 13671079) (.leaf 4763563)
private def node1240 : Tree := .fork 13671079 node1239 (.leaf 1)
private def node1241 : Tree := .fork 13671079 node1238 node1240
private def node1242 : Tree := .fork 13671079 node1236 node1241
private def node1243 : Tree := .fork 11427439 (.leaf 11151889) (.leaf 11427439)
private def node1244 : Tree := .fork 11427439 (.leaf 7167877) node1243
private def node1245 : Tree := .fork 5478913 (.leaf 5180593) (.leaf 5478913)
private def node1246 : Tree := .fork 5478913 node1245 (.leaf 1)
private def node1247 : Tree := .fork 11427439 node1244 node1246
private def node1248 : Tree := .fork 7167877 (.leaf 7167877) node451
private def node1249 : Tree := .fork 3186733 (.leaf 3186733) (.leaf 2749813)
private def node1250 : Tree := .fork 3186733 node1249 (.leaf 1)
private def node1251 : Tree := .fork 7167877 node1248 node1250
private def node1252 : Tree := .fork 11427439 node1247 node1251
private def node1253 : Tree := .fork 13671079 node1242 node1252
private def node1254 : Tree := .fork 8971198 (.leaf 4518226) (.leaf 8971198)
private def node1255 : Tree := .fork 3517666 (.leaf 1) (.leaf 3517666)
private def node1256 : Tree := .fork 8971198 node1254 node1255
private def node1257 : Tree := .fork 4518226 (.leaf 4518226) (.leaf 1)
private def node1258 : Tree := .fork 14335753 node1257 (.leaf 14335753)
private def node1259 : Tree := .fork 14335753 node1256 node1258
private def node1260 : Tree := .fork 10482421 (.leaf 7973101) (.leaf 10482421)
private def node1261 : Tree := .fork 14335753 node1260 (.leaf 14335753)
private def node1262 : Tree := .fork 14335753 (.leaf 11826433) (.leaf 14335753)
private def node1263 : Tree := .fork 14335753 node1262 (.leaf 1)
private def node1264 : Tree := .fork 14335753 node1261 node1263
private def node1265 : Tree := .fork 14335753 node1259 node1264
private def node1266 : Tree := .fork 3343249 (.leaf 3147889) (.leaf 3343249)
private def node1267 : Tree := .fork 8983201 (.leaf 8328481) (.leaf 8983201)
private def node1268 : Tree := .fork 8983201 node1266 node1267
private def node1269 : Tree := .fork 1355965 (.leaf 1160605) (.leaf 1355965)
private def node1270 : Tree := .fork 1355965 node1269 (.leaf 1)
private def node1271 : Tree := .fork 8983201 node1268 node1270
private def node1272 : Tree := .fork 11585941 (.leaf 11149021) (.leaf 11585941)
private def node1273 : Tree := .fork 14335753 (.leaf 14005753) (.leaf 14335753)
private def node1274 : Tree := .fork 14335753 node1272 node1273
private def node1275 : Tree := .fork 14335753 node1274 node302
private def node1276 : Tree := .fork 14335753 node1271 node1275
private def node1277 : Tree := .fork 14335753 node1265 node1276
private def node1278 : Tree := .fork 14335753 node1253 node1277
private def node1279 : Tree := .fork 4707889 (.leaf 4707889) (.leaf 2587753)
private def node1280 : Tree := .fork 5661313 (.leaf 4539313) (.leaf 5661313)
private def node1281 : Tree := .fork 5661313 node1279 node1280
private def node1282 : Tree := .fork 2079001 (.leaf 1) (.leaf 2079001)
private def node1283 : Tree := .fork 14335753 (.leaf 12058645) (.leaf 14335753)
private def node1284 : Tree := .fork 14335753 node1282 node1283
private def node1285 : Tree := .fork 14335753 node1281 node1284
private def node1286 : Tree := .fork 12160141 (.leaf 9551821) (.leaf 12160141)
private def node1287 : Tree := .fork 14335753 node1286 (.leaf 14335753)
private def node1288 : Tree := .fork 3056203 (.leaf 3056203) (.leaf 1)
private def node1289 : Tree := .fork 3056203 node1288 (.leaf 1)
private def node1290 : Tree := .fork 14335753 node1287 node1289
private def node1291 : Tree := .fork 14335753 node1285 node1290
private def node1292 : Tree := .fork 2908315 (.leaf 1987285) (.leaf 2908315)
private def node1293 : Tree := .fork 7167877 node1292 (.leaf 7167877)
private def node1294 : Tree := .fork 7167877 node1293 (.leaf 1)
private def node1295 : Tree := .fork 13571383 (.leaf 11776183) (.leaf 13571383)
private def node1296 : Tree := .fork 13571383 node1295 (.leaf 7167877)
private def node1297 : Tree := .fork 13571383 node1296 (.leaf 1)
private def node1298 : Tree := .fork 13571383 node1294 node1297
private def node1299 : Tree := .fork 14335753 node1291 node1298
private def node1300 : Tree := .fork 12470593 (.leaf 11000113) (.leaf 12470593)
private def node1301 : Tree := .fork 12397057 (.leaf 11275057) (.leaf 12397057)
private def node1302 : Tree := .fork 12470593 node1300 node1301
private def node1303 : Tree := .fork 14335753 (.leaf 8829265) (.leaf 14335753)
private def node1304 : Tree := .fork 14335753 node1302 node1303
private def node1305 : Tree := .fork 10482421 (.leaf 8965741) (.leaf 10482421)
private def node1306 : Tree := .fork 14335753 node1305 (.leaf 14335753)
private def node1307 : Tree := .fork 14335753 (.leaf 13307473) (.leaf 14335753)
private def node1308 : Tree := .fork 14335753 node1307 (.leaf 14335753)
private def node1309 : Tree := .fork 14335753 node1306 node1308
private def node1310 : Tree := .fork 14335753 node1304 node1309
private def node1311 : Tree := .fork 14335753 (.leaf 11098861) (.leaf 14335753)
private def node1312 : Tree := .fork 9111577 (.leaf 9111577) (.leaf 7167877)
private def node1313 : Tree := .fork 14335753 node1311 node1312
private def node1314 : Tree := .fork 8662141 (.leaf 7046461) (.leaf 8662141)
private def node1315 : Tree := .fork 11640313 (.leaf 11418553) (.leaf 11640313)
private def node1316 : Tree := .fork 11640313 node1314 node1315
private def node1317 : Tree := .fork 14335753 node1316 node568
private def node1318 : Tree := .fork 14335753 node1313 node1317
private def node1319 : Tree := .fork 14335753 node1310 node1318
private def node1320 : Tree := .fork 14335753 node1299 node1319
private def node1321 : Tree := .fork 14335753 node1278 node1320
private def node1322 : Tree := .fork 1315138 (.leaf 1) (.leaf 1315138)
private def node1323 : Tree := .fork 14335753 node196 node1322
private def node1324 : Tree := .fork 14335753 node196 (.leaf 1)
private def node1325 : Tree := .fork 14335753 node1323 node1324
private def node1326 : Tree := .fork 14335753 node460 node1325
private def node1327 : Tree := .fork 14335753 node1326 node462
private def node1328 : Tree := .fork 10102594 node496 (.leaf 1)
private def node1329 : Tree := .fork 2080321 (.leaf 2080321) (.leaf 1)
private def node1330 : Tree := .fork 2080321 (.leaf 1) node1329
private def node1331 : Tree := .fork 10102594 node1328 node1330
private def node1332 : Tree := .fork 3995971 (.leaf 1) (.leaf 3995971)
private def node1333 : Tree := .fork 3020677 (.leaf 3020677) (.leaf 1)
private def node1334 : Tree := .fork 3995971 node1332 node1333
private def node1335 : Tree := .fork 4017091 (.leaf 1) (.leaf 4017091)
private def node1336 : Tree := .fork 258721 (.leaf 258721) (.leaf 1)
private def node1337 : Tree := .fork 4017091 node1335 node1336
private def node1338 : Tree := .fork 4017091 node1334 node1337
private def node1339 : Tree := .fork 10102594 node1331 node1338
private def node1340 : Tree := .fork 805396 (.leaf 1) (.leaf 805396)
private def node1341 : Tree := .fork 805396 node1340 (.leaf 1)
private def node1342 : Tree := .fork 7167877 (.leaf 7167877) (.leaf 5623969)
private def node1343 : Tree := .fork 7167877 node1342 (.leaf 1)
private def node1344 : Tree := .fork 7167877 node1341 node1343
private def node1345 : Tree := .fork 7167877 node1344 node548
private def node1346 : Tree := .fork 10102594 node1339 node1345
private def node1347 : Tree := .fork 14335753 node1327 node1346
private def node1348 : Tree := .fork 3738676 (.leaf 3738676) (.leaf 1)
private def node1349 : Tree := .fork 3738676 (.leaf 1) node1348
private def node1350 : Tree := .fork 4251013 node543 node765
private def node1351 : Tree := .fork 4251013 node1349 node1350
private def node1352 : Tree := .fork 4251013 node1351 node553
private def node1353 : Tree := .fork 7167877 (.leaf 6398647) (.leaf 7167877)
private def node1354 : Tree := .fork 7167877 (.leaf 1) node1353
private def node1355 : Tree := .fork 7167877 node1354 (.leaf 1)
private def node1356 : Tree := .fork 7167877 node554 (.leaf 7167877)
private def node1357 : Tree := .fork 7167877 node1356 (.leaf 1)
private def node1358 : Tree := .fork 7167877 node1355 node1357
private def node1359 : Tree := .fork 7167877 node1352 node1358
private def node1360 : Tree := .fork 2981221 node587 node593
private def node1361 : Tree := .fork 7167877 node1360 node589
private def node1362 : Tree := .fork 7167877 node1359 node1361
private def node1363 : Tree := .fork 14335753 node1347 node1362
private def node1364 : Tree := .fork 14335753 node1321 node1363
private def node1365 : Tree := .fork 9796441 node723 node738
private def node1366 : Tree := .fork 10063423 node726 node461
private def node1367 : Tree := .fork 10063423 node1365 node1366
private def node1368 : Tree := .fork 7977313 node751 node763
private def node1369 : Tree := .fork 12481663 node754 node461
private def node1370 : Tree := .fork 12481663 node1368 node1369
private def node1371 : Tree := .fork 12481663 node1367 node1370
private def node1372 : Tree := .fork 2857669 node730 node742
private def node1373 : Tree := .fork 12309001 node733 node745
private def node1374 : Tree := .fork 12309001 node1372 node1373
private def node1375 : Tree := .fork 7488073 node756 (.leaf 1)
private def node1376 : Tree := .fork 4251013 node758 node766
private def node1377 : Tree := .fork 7488073 node1375 node1376
private def node1378 : Tree := .fork 12309001 node1374 node1377
private def node1379 : Tree := .fork 12481663 node1371 node1378
private def node1380 : Tree := .fork 7167877 node812 node461
private def node1381 : Tree := .fork 7656277 node814 node824
private def node1382 : Tree := .fork 7656277 node1380 node1381
private def node1383 : Tree := .fork 7167877 node833 node461
private def node1384 : Tree := .fork 7167877 (.leaf 1) node461
private def node1385 : Tree := .fork 7167877 node1383 node1384
private def node1386 : Tree := .fork 7656277 node1382 node1385
private def node1387 : Tree := .fork 8576035 node817 node827
private def node1388 : Tree := .fork 5874787 node819 (.leaf 1)
private def node1389 : Tree := .fork 8576035 node1387 node1388
private def node1390 : Tree := .fork 476521 (.leaf 1) node840
private def node1391 : Tree := .fork 5238205 node836 (.leaf 1)
private def node1392 : Tree := .fork 5238205 node1390 node1391
private def node1393 : Tree := .fork 8576035 node1389 node1392
private def node1394 : Tree := .fork 8576035 node1386 node1393
private def node1395 : Tree := .fork 12481663 node1379 node1394
private def node1396 : Tree := .fork 10494001 node773 (.leaf 1)
private def node1397 : Tree := .fork 2384458 node775 node784
private def node1398 : Tree := .fork 10494001 node1396 node1397
private def node1399 : Tree := .fork 11748001 node792 node802
private def node1400 : Tree := .fork 6813865 node794 node794
private def node1401 : Tree := .fork 11748001 node1399 node1400
private def node1402 : Tree := .fork 11748001 node1398 node1401
private def node1403 : Tree := .fork 7604305 node780 node788
private def node1404 : Tree := .fork 6152305 node799 node806
private def node1405 : Tree := .fork 7604305 node1403 node1404
private def node1406 : Tree := .fork 11748001 node1402 node1405
private def node1407 : Tree := .fork 4783933 node847 node856
private def node1408 : Tree := .fork 2695441 (.leaf 1) node864
private def node1409 : Tree := .fork 5360593 (.leaf 1) node866
private def node1410 : Tree := .fork 5360593 node1408 node1409
private def node1411 : Tree := .fork 5360593 node1407 node1410
private def node1412 : Tree := .fork 1028281 node849 (.leaf 1)
private def node1413 : Tree := .fork 4823941 node851 (.leaf 1)
private def node1414 : Tree := .fork 4823941 node1412 node1413
private def node1415 : Tree := .fork 2120581 node860 (.leaf 1)
private def node1416 : Tree := .fork 2120581 (.leaf 1) node1415
private def node1417 : Tree := .fork 4823941 node1414 node1416
private def node1418 : Tree := .fork 5360593 node1411 node1417
private def node1419 : Tree := .fork 11748001 node1406 node1418
private def node1420 : Tree := .fork 12481663 node1395 node1419
private def node1421 : Tree := .fork 6181345 node616 node634
private def node1422 : Tree := .fork 8268481 node623 node641
private def node1423 : Tree := .fork 8268481 node1421 node1422
private def node1424 : Tree := .fork 6409921 node654 node663
private def node1425 : Tree := .fork 8268481 node657 node668
private def node1426 : Tree := .fork 8268481 node1424 node1425
private def node1427 : Tree := .fork 8268481 node1423 node1426
private def node1428 : Tree := .fork 5673613 node681 node698
private def node1429 : Tree := .fork 5780059 node688 node702
private def node1430 : Tree := .fork 5780059 node1428 node1429
private def node1431 : Tree := .fork 5673613 node711 (.leaf 1)
private def node1432 : Tree := .fork 5333077 node702 node717
private def node1433 : Tree := .fork 5673613 node1431 node1432
private def node1434 : Tree := .fork 5780059 node1430 node1433
private def node1435 : Tree := .fork 8268481 node1427 node1434
private def node1436 : Tree := .fork 12481663 node875 node882
private def node1437 : Tree := .fork 10911121 node878 node885
private def node1438 : Tree := .fork 12481663 node1436 node1437
private def node1439 : Tree := .fork 11748001 node890 node896
private def node1440 : Tree := .fork 8674441 node892 node899
private def node1441 : Tree := .fork 11748001 node1439 node1440
private def node1442 : Tree := .fork 12481663 node1438 node1441
private def node1443 : Tree := .fork 7161055 node905 node838
private def node1444 : Tree := .fork 8576035 node908 node912
private def node1445 : Tree := .fork 8576035 node1443 node1444
private def node1446 : Tree := .fork 4823941 node917 node862
private def node1447 : Tree := .fork 5360593 node919 node923
private def node1448 : Tree := .fork 5360593 node1446 node1447
private def node1449 : Tree := .fork 8576035 node1445 node1448
private def node1450 : Tree := .fork 12481663 node1442 node1449
private def node1451 : Tree := .fork 9811837 (.leaf 0) (.leaf 9811837)
private def node1452 : Tree := .fork 9811837 (.leaf 0) node1451
private def node1453 : Tree := .fork 1735957 (.leaf 1735957) (.leaf 1)
private def node1454 : Tree := .fork 5327509 node930 node1453
private def node1455 : Tree := .fork 9811837 node1452 node1454
private def node1456 : Tree := .fork 7167877 (.leaf 7167877) (.leaf 4041349)
private def node1457 : Tree := .fork 7174699 (.leaf 7174699) (.leaf 6281749)
private def node1458 : Tree := .fork 7174699 node1456 node1457
private def node1459 : Tree := .fork 7167877 (.leaf 7167877) (.leaf 5004397)
private def node1460 : Tree := .fork 7167877 node1459 (.leaf 1)
private def node1461 : Tree := .fork 7174699 node1458 node1460
private def node1462 : Tree := .fork 9811837 node1455 node1461
private def node1463 : Tree := .fork 10644205 (.leaf 10644205) (.leaf 10267849)
private def node1464 : Tree := .fork 4296649 (.leaf 3841753) (.leaf 4296649)
private def node1465 : Tree := .fork 10644205 node1463 node1464
private def node1466 : Tree := .fork 2158291 (.leaf 1) (.leaf 2158291)
private def node1467 : Tree := .fork 5406745 (.leaf 5406745) (.leaf 1)
private def node1468 : Tree := .fork 5406745 node1466 node1467
private def node1469 : Tree := .fork 10644205 node1465 node1468
private def node1470 : Tree := .fork 10644205 node1469 node950
private def node1471 : Tree := .fork 10644205 node1462 node1470
private def node1472 : Tree := .fork 3302161 (.leaf 0) (.leaf 3302161)
private def node1473 : Tree := .fork 11704969 (.leaf 10254289) (.leaf 11704969)
private def node1474 : Tree := .fork 11704969 node1472 node1473
private def node1475 : Tree := .fork 9742129 (.leaf 9742129) (.leaf 6847681)
private def node1476 : Tree := .fork 9742129 node1475 (.leaf 7167877)
private def node1477 : Tree := .fork 11704969 node1474 node1476
private def node1478 : Tree := .fork 7167877 (.leaf 7167877) (.leaf 6691357)
private def node1479 : Tree := .fork 7167877 node986 node1478
private def node1480 : Tree := .fork 7167877 (.leaf 1) node1479
private def node1481 : Tree := .fork 11704969 node1477 node1480
private def node1482 : Tree := .fork 5888797 node984 node992
private def node1483 : Tree := .fork 11704969 node1481 node1482
private def node1484 : Tree := .fork 11704969 node1471 node1483
private def node1485 : Tree := .fork 10201489 (.leaf 10201489) (.leaf 7868137)
private def node1486 : Tree := .fork 8084473 (.leaf 8084473) (.leaf 1)
private def node1487 : Tree := .fork 10201489 node1485 node1486
private def node1488 : Tree := .fork 8084473 (.leaf 7167877) node1486
private def node1489 : Tree := .fork 10201489 node1487 node1488
private def node1490 : Tree := .fork 6667933 (.leaf 6667933) (.leaf 4645693)
private def node1491 : Tree := .fork 7167877 node302 node1490
private def node1492 : Tree := .fork 7167877 node1491 node302
private def node1493 : Tree := .fork 10201489 node1489 node1492
private def node1494 : Tree := .fork 12188773 (.leaf 12188773) (.leaf 1)
private def node1495 : Tree := .fork 12188773 node1494 (.leaf 1)
private def node1496 : Tree := .fork 12188773 (.leaf 1) node1495
private def node1497 : Tree := .fork 2595868 (.leaf 1) (.leaf 2595868)
private def node1498 : Tree := .fork 2595868 node1497 node967
private def node1499 : Tree := .fork 2595868 node1498 (.leaf 1)
private def node1500 : Tree := .fork 12188773 node1496 node1499
private def node1501 : Tree := .fork 12188773 node1493 node1500
private def node1502 : Tree := .fork 10378369 (.leaf 8316529) (.leaf 10378369)
private def node1503 : Tree := .fork 10378369 node1502 (.leaf 1)
private def node1504 : Tree := .fork 10378369 node1503 node500
private def node1505 : Tree := .fork 8861437 (.leaf 1) (.leaf 8861437)
private def node1506 : Tree := .fork 9002677 (.leaf 1) (.leaf 9002677)
private def node1507 : Tree := .fork 9002677 node1505 node1506
private def node1508 : Tree := .fork 7167877 node302 (.leaf 7167877)
private def node1509 : Tree := .fork 9002677 node1507 node1508
private def node1510 : Tree := .fork 10378369 node1504 node1509
private def node1511 : Tree := .fork 4725877 node1001 (.leaf 1)
private def node1512 : Tree := .fork 10378369 node1510 node1511
private def node1513 : Tree := .fork 12188773 node1501 node1512
private def node1514 : Tree := .fork 12188773 node1484 node1513
private def node1515 : Tree := .fork 9817528 (.leaf 9817528) (.leaf 533356)
private def node1516 : Tree := .fork 10818088 (.leaf 9817528) (.leaf 10818088)
private def node1517 : Tree := .fork 10818088 node1515 node1516
private def node1518 : Tree := .fork 9817528 (.leaf 9817528) (.leaf 9109039)
private def node1519 : Tree := .fork 9817528 node1518 (.leaf 1)
private def node1520 : Tree := .fork 10818088 node1517 node1519
private def node1521 : Tree := .fork 10818088 node1520 node1027
private def node1522 : Tree := .fork 6007273 (.leaf 6007273) (.leaf 5513593)
private def node1523 : Tree := .fork 6007273 (.leaf 6007273) (.leaf 5352553)
private def node1524 : Tree := .fork 6007273 node1522 node1523
private def node1525 : Tree := .fork 6007273 (.leaf 6007273) (.leaf 5811913)
private def node1526 : Tree := .fork 5224177 (.leaf 5224177) (.leaf 1)
private def node1527 : Tree := .fork 6007273 node1525 node1526
private def node1528 : Tree := .fork 6007273 node1524 node1527
private def node1529 : Tree := .fork 6007273 node1528 (.leaf 1)
private def node1530 : Tree := .fork 10818088 node1521 node1529
private def node1531 : Tree := .fork 5370013 (.leaf 1) node1046
private def node1532 : Tree := .fork 5370013 node1531 (.leaf 1)
private def node1533 : Tree := .fork 10818088 node1530 node1532
private def node1534 : Tree := .fork 1727545 (.leaf 1389625) (.leaf 1727545)
private def node1535 : Tree := .fork 1727545 node1534 (.leaf 1)
private def node1536 : Tree := .fork 1389625 node68 (.leaf 1)
private def node1537 : Tree := .fork 1727545 node1535 node1536
private def node1538 : Tree := .fork 6482185 node69 node69
private def node1539 : Tree := .fork 6482185 node69 (.leaf 1)
private def node1540 : Tree := .fork 6482185 node1538 node1539
private def node1541 : Tree := .fork 6482185 node1537 node1540
private def node1542 : Tree := .fork 1543909 node1037 (.leaf 1)
private def node1543 : Tree := .fork 6482185 node1541 node1542
private def node1544 : Tree := .fork 9953569 node72 (.leaf 1)
private def node1545 : Tree := .fork 9375409 node1049 (.leaf 1)
private def node1546 : Tree := .fork 9953569 node1544 node1545
private def node1547 : Tree := .fork 2523841 (.leaf 1) (.leaf 2523841)
private def node1548 : Tree := .fork 2997061 node1054 node1547
private def node1549 : Tree := .fork 2997061 node1548 (.leaf 1)
private def node1550 : Tree := .fork 9953569 node1546 node1549
private def node1551 : Tree := .fork 9953569 node1550 (.leaf 1)
private def node1552 : Tree := .fork 9953569 node1543 node1551
private def node1553 : Tree := .fork 10818088 node1533 node1552
private def node1554 : Tree := .fork 12188773 node1514 node1553
private def node1555 : Tree := .fork 14335753 node1215 node1218
private def node1556 : Tree := .fork 8460967 node1216 node1219
private def node1557 : Tree := .fork 14335753 node1555 node1556
private def node1558 : Tree := .fork 14335753 node1222 node1225
private def node1559 : Tree := .fork 8460967 node1223 node1226
private def node1560 : Tree := .fork 14335753 node1558 node1559
private def node1561 : Tree := .fork 14335753 node1557 node1560
private def node1562 : Tree := .fork 9796441 node1365 node1368
private def node1563 : Tree := .fork 12481663 node1366 node1369
private def node1564 : Tree := .fork 12481663 node1562 node1563
private def node1565 : Tree := .fork 7488073 node1372 node1375
private def node1566 : Tree := .fork 12309001 node1373 node1376
private def node1567 : Tree := .fork 12309001 node1565 node1566
private def node1568 : Tree := .fork 12481663 node1564 node1567
private def node1569 : Tree := .fork 7167877 node1380 node1383
private def node1570 : Tree := .fork 7656277 node1381 node1384
private def node1571 : Tree := .fork 7656277 node1569 node1570
private def node1572 : Tree := .fork 8576035 node1387 node1390
private def node1573 : Tree := .fork 5874787 node1388 node1391
private def node1574 : Tree := .fork 8576035 node1572 node1573
private def node1575 : Tree := .fork 8576035 node1571 node1574
private def node1576 : Tree := .fork 12481663 node1568 node1575
private def node1577 : Tree := .fork 11748001 node1396 node1399
private def node1578 : Tree := .fork 6813865 node1397 node1400
private def node1579 : Tree := .fork 11748001 node1577 node1578
private def node1580 : Tree := .fork 5506489 node780 node799
private def node1581 : Tree := .fork 7604305 node788 node806
private def node1582 : Tree := .fork 7604305 node1580 node1581
private def node1583 : Tree := .fork 11748001 node1579 node1582
private def node1584 : Tree := .fork 4783933 node847 node1408
private def node1585 : Tree := .fork 5360593 node856 node1409
private def node1586 : Tree := .fork 5360593 node1584 node1585
private def node1587 : Tree := .fork 1028281 node1412 (.leaf 1)
private def node1588 : Tree := .fork 4823941 node1413 node1415
private def node1589 : Tree := .fork 4823941 node1587 node1588
private def node1590 : Tree := .fork 5360593 node1586 node1589
private def node1591 : Tree := .fork 11748001 node1583 node1590
private def node1592 : Tree := .fork 12481663 node1576 node1591
private def node1593 : Tree := .fork 8796025 node873 node880
private def node1594 : Tree := .fork 12481663 node874 node881
private def node1595 : Tree := .fork 12481663 node1593 node1594
private def node1596 : Tree := .fork 9796441 node876 node883
private def node1597 : Tree := .fork 10911121 node877 node884
private def node1598 : Tree := .fork 10911121 node1596 node1597
private def node1599 : Tree := .fork 12481663 node1595 node1598
private def node1600 : Tree := .fork 11748001 node888 node894
private def node1601 : Tree := .fork 6813865 node889 node895
private def node1602 : Tree := .fork 11748001 node1600 node1601
private def node1603 : Tree := .fork 8674441 (.leaf 1) node897
private def node1604 : Tree := .fork 7604305 node891 node898
private def node1605 : Tree := .fork 8674441 node1603 node1604
private def node1606 : Tree := .fork 11748001 node1602 node1605
private def node1607 : Tree := .fork 12481663 node1599 node1606
private def node1608 : Tree := .fork 7161055 node903 node834
private def node1609 : Tree := .fork 6612487 node904 node837
private def node1610 : Tree := .fork 7161055 node1608 node1609
private def node1611 : Tree := .fork 8576035 node906 node910
private def node1612 : Tree := .fork 7656277 node907 node911
private def node1613 : Tree := .fork 8576035 node1611 node1612
private def node1614 : Tree := .fork 8576035 node1610 node1613
private def node1615 : Tree := .fork 4783933 node915 (.leaf 1)
private def node1616 : Tree := .fork 4823941 node916 node861
private def node1617 : Tree := .fork 4823941 node1615 node1616
private def node1618 : Tree := .fork 2695441 (.leaf 1) node921
private def node1619 : Tree := .fork 5360593 node918 node922
private def node1620 : Tree := .fork 5360593 node1618 node1619
private def node1621 : Tree := .fork 5360593 node1617 node1620
private def node1622 : Tree := .fork 8576035 node1614 node1621
private def node1623 : Tree := .fork 12481663 node1607 node1622
private def node1624 : Tree := .fork 14931301 node31 node36
private def node1625 : Tree := .fork 10378369 node33 node33
private def node1626 : Tree := .fork 14931301 node1624 node1625
private def node1627 : Tree := .fork 20724565 node41 node47
private def node1628 : Tree := .fork 10378369 node43 node43
private def node1629 : Tree := .fork 20724565 node1627 node1628
private def node1630 : Tree := .fork 20724565 node1626 node1629
private def node1631 : Tree := .fork 20724565 node1064 node1067
private def node1632 : Tree := .fork 10378369 node1065 node1065
private def node1633 : Tree := .fork 20724565 node1631 node1632
private def node1634 : Tree := .fork 10378369 node55 node61
private def node1635 : Tree := .fork 10378369 node57 node63
private def node1636 : Tree := .fork 10378369 node1634 node1635
private def node1637 : Tree := .fork 9109039 node67 (.leaf 1)
private def node1638 : Tree := .fork 9953569 node70 node74
private def node1639 : Tree := .fork 9953569 node1637 node1638
private def node1640 : Tree := .fork 10378369 node1636 node1639
private def node1641 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 9946657)
private def node1642 : Tree := .fork 4272331 (.leaf 4272331) (.leaf 1)
private def node1643 : Tree := .fork 14335753 node1641 node1642
private def node1644 : Tree := .fork 4272331 node1642 (.leaf 1)
private def node1645 : Tree := .fork 14335753 node1643 node1644
private def node1646 : Tree := .fork 6467617 (.leaf 4134265) (.leaf 6467617)
private def node1647 : Tree := .fork 6019225 (.leaf 6019225) (.leaf 3957385)
private def node1648 : Tree := .fork 6467617 node1646 node1647
private def node1649 : Tree := .fork 1854091 (.leaf 1783723) (.leaf 1854091)
private def node1650 : Tree := .fork 6774871 (.leaf 3424633) (.leaf 6774871)
private def node1651 : Tree := .fork 6774871 node1649 node1650
private def node1652 : Tree := .fork 6774871 node1648 node1651
private def node1653 : Tree := .fork 14335753 node1645 node1652
private def node1654 : Tree := .fork 6467617 node1646 node1649
private def node1655 : Tree := .fork 6774871 node1647 node1650
private def node1656 : Tree := .fork 6774871 node1654 node1655
private def node1657 : Tree := .fork 6067273 (.leaf 5146393) (.leaf 6067273)
private def node1658 : Tree := .fork 6067273 (.leaf 1) node1657
private def node1659 : Tree := .fork 6067273 node1657 (.leaf 1)
private def node1660 : Tree := .fork 6067273 node1658 node1659
private def node1661 : Tree := .fork 6774871 node1656 node1660
private def node1662 : Tree := .fork 14335753 node1653 node1661
private def node1663 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 1157983)
private def node1664 : Tree := .fork 9057289 (.leaf 7270009) (.leaf 9057289)
private def node1665 : Tree := .fork 14335753 node1663 node1664
private def node1666 : Tree := .fork 9057289 node1664 (.leaf 1)
private def node1667 : Tree := .fork 14335753 node1665 node1666
private def node1668 : Tree := .fork 14335753 (.leaf 346993) (.leaf 14335753)
private def node1669 : Tree := .fork 5474317 (.leaf 1) (.leaf 5474317)
private def node1670 : Tree := .fork 14335753 node1668 node1669
private def node1671 : Tree := .fork 9690061 (.leaf 7667821) (.leaf 9690061)
private def node1672 : Tree := .fork 9690061 node1671 node219
private def node1673 : Tree := .fork 14335753 node1670 node1672
private def node1674 : Tree := .fork 14335753 node1667 node1673
private def node1675 : Tree := .fork 14335753 node1668 node1671
private def node1676 : Tree := .fork 5474317 node1669 node219
private def node1677 : Tree := .fork 14335753 node1675 node1676
private def node1678 : Tree := .fork 9097549 (.leaf 6978289) (.leaf 9097549)
private def node1679 : Tree := .fork 9097549 (.leaf 1) node1678
private def node1680 : Tree := .fork 9097549 node1678 (.leaf 1)
private def node1681 : Tree := .fork 9097549 node1679 node1680
private def node1682 : Tree := .fork 14335753 node1677 node1681
private def node1683 : Tree := .fork 14335753 node1674 node1682
private def node1684 : Tree := .fork 14335753 node1662 node1683
private def node1685 : Tree := .fork 13867288 (.leaf 13867288) (.leaf 7770793)
private def node1686 : Tree := .fork 11951296 (.leaf 11951296) (.leaf 7521889)
private def node1687 : Tree := .fork 13867288 node1685 node1686
private def node1688 : Tree := .fork 12607261 (.leaf 12607261) (.leaf 11354581)
private def node1689 : Tree := .fork 8938981 (.leaf 8938981) (.leaf 7521889)
private def node1690 : Tree := .fork 12607261 node1688 node1689
private def node1691 : Tree := .fork 13867288 node1687 node1690
private def node1692 : Tree := .fork 12608209 (.leaf 2843536) (.leaf 12608209)
private def node1693 : Tree := .fork 4960345 (.leaf 4960345) (.leaf 4382185)
private def node1694 : Tree := .fork 12608209 node1692 node1693
private def node1695 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 13711393)
private def node1696 : Tree := .fork 8183449 (.leaf 6731449) (.leaf 8183449)
private def node1697 : Tree := .fork 14335753 node1695 node1696
private def node1698 : Tree := .fork 14335753 node1694 node1697
private def node1699 : Tree := .fork 14335753 node1691 node1698
private def node1700 : Tree := .fork 14335753 (.leaf 14335753) (.leaf 10457518)
private def node1701 : Tree := .fork 14335753 (.leaf 14335753) node1700
private def node1702 : Tree := .fork 12466021 (.leaf 2026753) (.leaf 12466021)
private def node1703 : Tree := .fork 12466021 node1702 (.leaf 10084741)
private def node1704 : Tree := .fork 14335753 node1701 node1703
private def node1705 : Tree := .fork 14335753 (.leaf 757357) (.leaf 14335753)
private def node1706 : Tree := .fork 12514321 (.leaf 4960345) (.leaf 12514321)
private def node1707 : Tree := .fork 14335753 node1705 node1706
private def node1708 : Tree := .fork 14335753 (.leaf 12255433) (.leaf 14335753)
private def node1709 : Tree := .fork 7927369 (.leaf 7460089) (.leaf 7927369)
private def node1710 : Tree := .fork 14335753 node1708 node1709
private def node1711 : Tree := .fork 14335753 node1707 node1710
private def node1712 : Tree := .fork 14335753 node1704 node1711
private def node1713 : Tree := .fork 14335753 node1699 node1712
private def node1714 : Tree := .fork 11761006 (.leaf 1) (.leaf 11761006)
private def node1715 : Tree := .fork 14335753 node1714 (.leaf 14335753)
private def node1716 : Tree := .fork 13271086 (.leaf 13271086) (.leaf 13020616)
private def node1717 : Tree := .fork 8975161 (.leaf 8515453) (.leaf 8975161)
private def node1718 : Tree := .fork 13271086 node1716 node1717
private def node1719 : Tree := .fork 14335753 node1715 node1718
private def node1720 : Tree := .fork 10339783 (.leaf 7853569) (.leaf 10339783)
private def node1721 : Tree := .fork 12215173 (.leaf 11338693) (.leaf 12215173)
private def node1722 : Tree := .fork 12215173 node1720 node1721
private def node1723 : Tree := .fork 10869433 (.leaf 4832893) (.leaf 10869433)
private def node1724 : Tree := .fork 11811913 (.leaf 11553193) (.leaf 11811913)
private def node1725 : Tree := .fork 11811913 node1723 node1724
private def node1726 : Tree := .fork 12215173 node1722 node1725
private def node1727 : Tree := .fork 14335753 node1719 node1726
private def node1728 : Tree := .fork 11739886 (.leaf 1) (.leaf 11739886)
private def node1729 : Tree := .fork 14335753 (.leaf 12508873) (.leaf 14335753)
private def node1730 : Tree := .fork 14335753 node1728 node1729
private def node1731 : Tree := .fork 14335753 node1730 (.leaf 14335753)
private def node1732 : Tree := .fork 10318663 (.leaf 7853569) (.leaf 10318663)
private def node1733 : Tree := .fork 11354533 (.leaf 9511813) (.leaf 11354533)
private def node1734 : Tree := .fork 11354533 node1732 node1733
private def node1735 : Tree := .fork 14335753 (.leaf 14077033) (.leaf 14335753)
private def node1736 : Tree := .fork 14335753 node1735 (.leaf 14335753)
private def node1737 : Tree := .fork 14335753 node1734 node1736
private def node1738 : Tree := .fork 14335753 node1731 node1737
private def node1739 : Tree := .fork 14335753 node1727 node1738
private def node1740 : Tree := .fork 14335753 node1713 node1739
private def node1741 : Tree := .fork 14335753 node1684 node1740
private def node1742 : Tree := .fork 13867288 node1685 node1688
private def node1743 : Tree := .fork 11951296 node1686 node1689
private def node1744 : Tree := .fork 13867288 node1742 node1743
private def node1745 : Tree := .fork 14335753 (.leaf 14335753) node1702
private def node1746 : Tree := .fork 14335753 node1700 (.leaf 10084741)
private def node1747 : Tree := .fork 14335753 node1745 node1746
private def node1748 : Tree := .fork 14335753 node1744 node1747
private def node1749 : Tree := .fork 14335753 node1692 node1695
private def node1750 : Tree := .fork 8183449 node1693 node1696
private def node1751 : Tree := .fork 14335753 node1749 node1750
private def node1752 : Tree := .fork 14335753 node1705 node1708
private def node1753 : Tree := .fork 12514321 node1706 node1709
private def node1754 : Tree := .fork 14335753 node1752 node1753
private def node1755 : Tree := .fork 14335753 node1751 node1754
private def node1756 : Tree := .fork 14335753 node1748 node1755
private def node1757 : Tree := .fork 13271086 node1714 node1716
private def node1758 : Tree := .fork 14335753 (.leaf 14335753) node1717
private def node1759 : Tree := .fork 14335753 node1757 node1758
private def node1760 : Tree := .fork 14335753 node1728 (.leaf 14335753)
private def node1761 : Tree := .fork 14335753 node1729 (.leaf 14335753)
private def node1762 : Tree := .fork 14335753 node1760 node1761
private def node1763 : Tree := .fork 14335753 node1759 node1762
private def node1764 : Tree := .fork 10869433 node1720 node1723
private def node1765 : Tree := .fork 12215173 node1721 node1724
private def node1766 : Tree := .fork 12215173 node1764 node1765
private def node1767 : Tree := .fork 14335753 node1732 node1735
private def node1768 : Tree := .fork 14335753 node1733 (.leaf 14335753)
private def node1769 : Tree := .fork 14335753 node1767 node1768
private def node1770 : Tree := .fork 14335753 node1766 node1769
private def node1771 : Tree := .fork 14335753 node1763 node1770
private def node1772 : Tree := .fork 14335753 node1756 node1771
private def node1773 : Tree := .fork 13569466 (.leaf 13569466) (.leaf 13530358)
private def node1774 : Tree := .fork 14335753 node1773 (.leaf 14335753)
private def node1775 : Tree := .fork 14335753 node1774 (.leaf 14335753)
private def node1776 : Tree := .fork 14335753 node197 node1775
private def node1777 : Tree := .fork 14335753 node1775 node197
private def node1778 : Tree := .fork 14335753 node1776 node1777
private def node1779 : Tree := .fork 14335753 (.leaf 1) node290
private def node1780 : Tree := .fork 14335753 node290 (.leaf 1)
private def node1781 : Tree := .fork 14335753 node1779 node1780
private def node1782 : Tree := .fork 14335753 node1781 (.leaf 14335753)
private def node1783 : Tree := .fork 14335753 node1782 node198
private def node1784 : Tree := .fork 14335753 node1778 node1783
private def node1785 : Tree := .fork 14335753 node1772 node1784
private def node1786 : Tree := .fork 14335753 node1741 node1785
private def node1787 : Tree := .fork 14335753 node1253 node1299
private def node1788 : Tree := .fork 14335753 node1327 node1359
private def node1789 : Tree := .fork 14335753 node1787 node1788
private def node1790 : Tree := .fork 14335753 node1277 node1319
private def node1791 : Tree := .fork 10102594 node1346 node1361
private def node1792 : Tree := .fork 14335753 node1790 node1791
private def node1793 : Tree := .fork 14335753 node1789 node1792
private def node1794 : Tree := .fork 14335753 node1787 node1790
private def node1795 : Tree := .fork 14335753 node1788 node1791
private def node1796 : Tree := .fork 14335753 node1794 node1795
private def node1797 : Tree := .fork 14335753 node309 node386
private def node1798 : Tree := .fork 14335753 node328 node400
private def node1799 : Tree := .fork 14335753 node1797 node1798
private def node1800 : Tree := .fork 14335753 node351 node416
private def node1801 : Tree := .fork 14335753 node368 node424
private def node1802 : Tree := .fork 14335753 node1800 node1801
private def node1803 : Tree := .fork 14335753 node1799 node1802
private def node1804 : Tree := .fork 7397713 node314 node390
private def node1805 : Tree := .fork 8460967 node336 node404
private def node1806 : Tree := .fork 8460967 node1804 node1805
private def node1807 : Tree := .fork 8460967 node356 node420
private def node1808 : Tree := .fork 5987635 node373 (.leaf 1)
private def node1809 : Tree := .fork 8460967 node1807 node1808
private def node1810 : Tree := .fork 8460967 node1806 node1809
private def node1811 : Tree := .fork 14335753 node1803 node1810
private def node1812 : Tree := .fork 8796025 node723 node751
private def node1813 : Tree := .fork 9796441 node738 node763
private def node1814 : Tree := .fork 9796441 node1812 node1813
private def node1815 : Tree := .fork 12481663 node726 node754
private def node1816 : Tree := .fork 12481663 node1815 node462
private def node1817 : Tree := .fork 12481663 node1814 node1816
private def node1818 : Tree := .fork 7488073 node730 node756
private def node1819 : Tree := .fork 2319109 node742 (.leaf 1)
private def node1820 : Tree := .fork 7488073 node1818 node1819
private def node1821 : Tree := .fork 12309001 node733 node758
private def node1822 : Tree := .fork 10911121 node745 node766
private def node1823 : Tree := .fork 12309001 node1821 node1822
private def node1824 : Tree := .fork 12309001 node1820 node1823
private def node1825 : Tree := .fork 12481663 node1817 node1824
private def node1826 : Tree := .fork 7161055 node812 node833
private def node1827 : Tree := .fork 7167877 node1826 node462
private def node1828 : Tree := .fork 6612487 node814 (.leaf 1)
private def node1829 : Tree := .fork 7656277 node824 node461
private def node1830 : Tree := .fork 7656277 node1828 node1829
private def node1831 : Tree := .fork 7656277 node1827 node1830
private def node1832 : Tree := .fork 4986139 node817 (.leaf 1)
private def node1833 : Tree := .fork 8576035 node827 node840
private def node1834 : Tree := .fork 8576035 node1832 node1833
private def node1835 : Tree := .fork 5874787 node819 node836
private def node1836 : Tree := .fork 5874787 node1835 (.leaf 1)
private def node1837 : Tree := .fork 8576035 node1834 node1836
private def node1838 : Tree := .fork 8576035 node1831 node1837
private def node1839 : Tree := .fork 12481663 node1825 node1838
private def node1840 : Tree := .fork 11748001 node773 node792
private def node1841 : Tree := .fork 8674441 (.leaf 1) node802
private def node1842 : Tree := .fork 11748001 node1840 node1841
private def node1843 : Tree := .fork 6813865 node775 node794
private def node1844 : Tree := .fork 6813865 node784 node794
private def node1845 : Tree := .fork 6813865 node1843 node1844
private def node1846 : Tree := .fork 11748001 node1842 node1845
private def node1847 : Tree := .fork 5506489 node779 node798
private def node1848 : Tree := .fork 5506489 node1847 (.leaf 1)
private def node1849 : Tree := .fork 7604305 node787 node805
private def node1850 : Tree := .fork 7604305 (.leaf 1) node1849
private def node1851 : Tree := .fork 7604305 node1848 node1850
private def node1852 : Tree := .fork 11748001 node1846 node1851
private def node1853 : Tree := .fork 5360593 node855 node866
private def node1854 : Tree := .fork 5360593 (.leaf 1) node1853
private def node1855 : Tree := .fork 5360593 node1584 node1854
private def node1856 : Tree := .fork 4823941 node851 node860
private def node1857 : Tree := .fork 4823941 node1856 (.leaf 1)
private def node1858 : Tree := .fork 4823941 node1587 node1857
private def node1859 : Tree := .fork 5360593 node1855 node1858
private def node1860 : Tree := .fork 11748001 node1852 node1859
private def node1861 : Tree := .fork 12481663 node1839 node1860
private def node1862 : Tree := .fork 9796441 node1814 node1820
private def node1863 : Tree := .fork 12481663 node1816 node1823
private def node1864 : Tree := .fork 12481663 node1862 node1863
private def node1865 : Tree := .fork 8576035 node1827 node1834
private def node1866 : Tree := .fork 7656277 node1830 node1836
private def node1867 : Tree := .fork 8576035 node1865 node1866
private def node1868 : Tree := .fork 12481663 node1864 node1867
private def node1869 : Tree := .fork 11748001 node1842 node1848
private def node1870 : Tree := .fork 7604305 node1845 node1850
private def node1871 : Tree := .fork 11748001 node1869 node1870
private def node1872 : Tree := .fork 4783933 node1584 node1587
private def node1873 : Tree := .fork 5360593 node1854 node1857
private def node1874 : Tree := .fork 5360593 node1872 node1873
private def node1875 : Tree := .fork 11748001 node1871 node1874
private def node1876 : Tree := .fork 12481663 node1868 node1875
private def node1877 : Tree := .fork 6409921 node1421 node1424
private def node1878 : Tree := .fork 8268481 node1422 node1425
private def node1879 : Tree := .fork 8268481 node1877 node1878
private def node1880 : Tree := .fork 5673613 node1428 node1431
private def node1881 : Tree := .fork 5780059 node1429 node1432
private def node1882 : Tree := .fork 5780059 node1880 node1881
private def node1883 : Tree := .fork 8268481 node1879 node1882
private def node1884 : Tree := .fork 20724565 node1624 node1627
private def node1885 : Tree := .fork 10378369 node1625 node1628
private def node1886 : Tree := .fork 20724565 node1884 node1885
private def node1887 : Tree := .fork 1 (.leaf 0) node1072
private def node1888 : Tree := .fork 9558085 node1070 node1073
private def node1889 : Tree := .fork 9558085 node1887 node1888
private def node1890 : Tree := .fork 12537427 node1076 node1079
private def node1891 : Tree := .fork 2880037 node1077 (.leaf 1)
private def node1892 : Tree := .fork 12537427 node1890 node1891
private def node1893 : Tree := .fork 12537427 node1889 node1892
private def node1894 : Tree := .fork 12537427 node1083 node1085
private def node1895 : Tree := .fork 12537427 node1894 node1891
private def node1896 : Tree := .fork 4157515 node1088 node93
private def node1897 : Tree := .fork 4157515 node1896 (.leaf 1)
private def node1898 : Tree := .fork 12537427 node1895 node1897
private def node1899 : Tree := .fork 12537427 node1893 node1898
def table0 : List Fee := [
  ⟨0,[1,2,5,6,8],⟨[1,2,5,6,8],node28⟩⟩,
  ⟨1,[5,6,0,2,8],⟨[1,2,4,10,20],node50⟩⟩,
  ⟨2,[6,8,0,1,5],⟨[1,2,3,7,15],node53⟩⟩,
  ⟨3,[0,1,2,5,6,8],⟨[2,6,8,14,16,18],(.leaf 0)⟩⟩,
  ⟨4,[0,1,2,5,6,8],⟨[1,5,6,13,14,16],(.leaf 0)⟩⟩,
  ⟨5,[1,6,0,2,8],⟨[4,10,12,22,36],node77⟩⟩,
  ⟨6,[1,2,5,8,0],⟨[3,4,7,10,11],node98⟩⟩,
  ⟨7,[1,5,6,0,2,8],⟨[2,6,8,10,20,34],(.leaf 0)⟩⟩,
  ⟨8,[2,6,0,1,5],⟨[3,7,9,17,29],node77⟩⟩,
  ⟨9,[0,1,2,5,6,8],⟨[8,16,18,28,30,32],(.leaf 0)⟩⟩,
  ⟨10,[2,6,8,0,1,5],⟨[1,5,6,7,15,27],(.leaf 0)⟩⟩,
  ⟨11,[0,1,2,5,6,8],⟨[6,14,16,26,28,30],(.leaf 0)⟩⟩,
  ⟨12,[0,1,2,5,6,8],⟨[5,13,14,25,26,28],(.leaf 0)⟩⟩]

def table1 : List Fee := [
  ⟨0,[1,2,3,5,6,7,8,9],⟨[1,2,3,5,6,7,8,9],node300⟩⟩,
  ⟨1,[5,6,7,0,2,3,8,9],⟨[1,2,3,4,10,11,20,21],node428⟩⟩,
  ⟨2,[6,8,0,1,3,5,7,9],⟨[1,2,3,7,9,15,17,19],node598⟩⟩,
  ⟨3,[7,0,9,1,2,5,6,8],⟨[1,2,3,6,8,14,16,18],node605⟩⟩,
  ⟨4,[0,1,2,3,5,6,7,8,9],⟨[1,5,6,7,13,14,15,16,17],(.leaf 0)⟩⟩,
  ⟨5,[1,6,7,0,2,3,8,9],⟨[4,10,11,12,22,23,36,37],node721⟩⟩,
  ⟨6,[1,2,5,7,8,0,3,9],⟨[3,4,7,9,10,11,21,35],node872⟩⟩,
  ⟨7,[1,3,5,6,0,9,2,8],⟨[2,4,6,8,10,11,20,34],node927⟩⟩,
  ⟨8,[2,6,0,1,3,5,7,9],⟨[3,7,9,17,19,29,31,33],node1063⟩⟩,
  ⟨9,[3,7,0,1,2,5,6,8],⟨[2,6,8,16,18,28,30,32],node1063⟩⟩,
  ⟨10,[2,6,8,0,1,3,5,7,9],⟨[1,5,6,7,15,17,27,29,31],(.leaf 0)⟩⟩,
  ⟨11,[3,7,0,9,1,2,5,6,8],⟨[1,5,6,7,14,16,26,28,30],(.leaf 0)⟩⟩,
  ⟨12,[0,1,2,3,5,6,7,8,9],⟨[5,13,14,15,25,26,27,28,29],(.leaf 0)⟩⟩]

def table2 : List Fee := [
  ⟨0,[1,3,5,7,9],⟨[1,3,5,7,9],node28⟩⟩,
  ⟨1,[5,7,0,3,9],⟨[1,3,4,11,21],node50⟩⟩,
  ⟨2,[0,1,3,5,7,9],⟨[3,7,9,15,17,19],(.leaf 0)⟩⟩,
  ⟨3,[7,0,9,1,5],⟨[1,2,3,6,14],node1069⟩⟩,
  ⟨4,[0,1,3,5,7,9],⟨[1,5,7,13,15,17],(.leaf 0)⟩⟩,
  ⟨5,[1,7,0,3,9],⟨[4,11,12,23,37],node77⟩⟩,
  ⟨6,[1,5,7,0,3,9],⟨[3,7,9,11,21,35],(.leaf 0)⟩⟩,
  ⟨7,[1,3,5,0,9],⟨[2,4,6,10,11],node1092⟩⟩,
  ⟨8,[0,1,3,5,7,9],⟨[9,17,19,29,31,33],(.leaf 0)⟩⟩,
  ⟨9,[3,7,0,1,5],⟨[2,6,8,16,28],node77⟩⟩,
  ⟨10,[0,1,3,5,7,9],⟨[7,15,17,27,29,31],(.leaf 0)⟩⟩,
  ⟨11,[3,7,0,9,1,5],⟨[1,5,6,7,14,26],(.leaf 0)⟩⟩,
  ⟨12,[0,1,3,5,7,9],⟨[5,13,15,25,27,29],(.leaf 0)⟩⟩]

def table3 : List Fee := [
  ⟨0,[1,2,4,5,6,8,10,12],⟨[1,2,4,5,6,8,10,12],node1211⟩⟩,
  ⟨1,[5,6,0,2,4,8,10,12],⟨[1,2,4,10,12,20,22,24],node1214⟩⟩,
  ⟨2,[6,8,0,10,1,4,5,12],⟨[1,2,3,4,7,11,15,23],node1229⟩⟩,
  ⟨3,[0,1,2,4,5,6,8,10,12],⟨[2,6,8,10,14,16,18,20,22],(.leaf 0)⟩⟩,
  ⟨4,[0,10,12,1,2,5,6,8],⟨[1,2,4,5,6,13,14,16],node1364⟩⟩,
  ⟨5,[1,6,0,2,4,8,10,12],⟨[4,10,12,22,24,36,38,40],node1063⟩⟩,
  ⟨6,[1,2,5,8,0,10,4,12],⟨[3,4,7,10,11,12,23,39],node1420⟩⟩,
  ⟨7,[1,5,6,0,2,4,8,10,12],⟨[2,6,8,10,20,22,34,36,38],(.leaf 0)⟩⟩,
  ⟨8,[2,6,0,10,1,4,5,12],⟨[3,7,9,11,17,21,29,37],node1435⟩⟩,
  ⟨9,[0,1,2,4,5,6,8,10,12],⟨[8,16,18,20,28,30,32,34,36],(.leaf 0)⟩⟩,
  ⟨10,[2,4,6,8,0,12,1,5],⟨[1,3,5,6,7,11,15,27],node1450⟩⟩,
  ⟨11,[4,0,10,12,1,2,5,6,8],⟨[2,6,8,10,14,16,26,28,30],(.leaf 0)⟩⟩,
  ⟨12,[4,0,10,1,2,5,6,8],⟨[1,5,6,13,14,25,26,28],node1554⟩⟩]

def table4 : List Fee := [
  ⟨0,[1,3,4,5,7,9,11,12],⟨[1,3,4,5,7,9,11,12],node1211⟩⟩,
  ⟨1,[5,7,0,3,4,9,11,12],⟨[1,3,4,11,12,21,23,24],node1214⟩⟩,
  ⟨2,[0,1,3,4,5,7,9,11,12],⟨[3,7,9,11,15,17,19,21,23],(.leaf 0)⟩⟩,
  ⟨3,[7,0,9,11,1,4,5,12],⟨[1,2,3,4,6,10,14,22],node1561⟩⟩,
  ⟨4,[0,11,12,1,3,5,7,9],⟨[1,3,4,5,7,13,15,17],node1364⟩⟩,
  ⟨5,[1,7,0,3,4,9,11,12],⟨[4,11,12,23,24,37,39,40],node1063⟩⟩,
  ⟨6,[1,5,7,0,3,4,9,11,12],⟨[3,7,9,11,21,23,35,37,39],(.leaf 0)⟩⟩,
  ⟨7,[1,3,5,0,9,11,4,12],⟨[2,4,6,10,11,12,22,38],node1592⟩⟩,
  ⟨8,[0,1,3,4,5,7,9,11,12],⟨[9,17,19,21,29,31,33,35,37],(.leaf 0)⟩⟩,
  ⟨9,[3,7,0,11,1,4,5,12],⟨[2,6,8,10,16,20,28,36],node1435⟩⟩,
  ⟨10,[4,0,11,12,1,3,5,7,9],⟨[3,7,9,11,15,17,27,29,31],(.leaf 0)⟩⟩,
  ⟨11,[3,4,7,0,9,12,1,5],⟨[1,2,5,6,7,10,14,26],node1623⟩⟩,
  ⟨12,[4,0,11,1,3,5,7,9],⟨[1,5,7,13,15,25,27,29],node1554⟩⟩]

def table5 : List Fee := [
  ⟨0,[2,4,8,10,12],⟨[2,4,8,10,12],node28⟩⟩,
  ⟨1,[0,2,4,8,10,12],⟨[4,10,12,20,22,24],(.leaf 0)⟩⟩,
  ⟨2,[8,0,10,4,12],⟨[2,3,4,11,23],node1630⟩⟩,
  ⟨3,[0,2,4,8,10,12],⟨[2,8,10,18,20,22],(.leaf 0)⟩⟩,
  ⟨4,[0,10,12,2,8],⟨[1,2,4,6,16],node1633⟩⟩,
  ⟨5,[0,2,4,8,10,12],⟨[12,22,24,36,38,40],(.leaf 0)⟩⟩,
  ⟨6,[2,8,0,10,4,12],⟨[4,10,11,12,23,39],(.leaf 0)⟩⟩,
  ⟨7,[0,2,4,8,10,12],⟨[10,20,22,34,36,38],(.leaf 0)⟩⟩,
  ⟨8,[2,0,10,4,12],⟨[3,9,11,21,37],node1640⟩⟩,
  ⟨9,[0,2,4,8,10,12],⟨[8,18,20,32,34,36],(.leaf 0)⟩⟩,
  ⟨10,[2,4,8,0,12],⟨[1,3,6,7,11],node1092⟩⟩,
  ⟨11,[4,0,10,12,2,8],⟨[2,6,8,10,16,30],(.leaf 0)⟩⟩,
  ⟨12,[4,0,10,2,8],⟨[1,5,6,14,28],node1640⟩⟩]

def table6 : List Fee := [
  ⟨0,[2,3,4,8,9,10,11,12],⟨[2,3,4,8,9,10,11,12],node1786⟩⟩,
  ⟨1,[0,2,3,4,8,9,10,11,12],⟨[4,10,11,12,20,21,22,23,24],(.leaf 0)⟩⟩,
  ⟨2,[8,0,10,3,4,9,11,12],⟨[2,3,4,9,11,19,21,23],node1793⟩⟩,
  ⟨3,[0,9,11,2,4,8,10,12],⟨[2,3,4,8,10,18,20,22],node1796⟩⟩,
  ⟨4,[0,10,11,12,2,3,8,9],⟨[1,2,3,4,6,7,16,17],node1811⟩⟩,
  ⟨5,[0,2,3,4,8,9,10,11,12],⟨[12,22,23,24,36,37,38,39,40],(.leaf 0)⟩⟩,
  ⟨6,[2,8,0,10,3,4,9,11,12],⟨[4,10,11,12,21,23,35,37,39],(.leaf 0)⟩⟩,
  ⟨7,[3,0,9,11,2,4,8,10,12],⟨[4,10,11,12,20,22,34,36,38],(.leaf 0)⟩⟩,
  ⟨8,[2,0,10,3,4,9,11,12],⟨[3,9,11,19,21,33,35,37],node1554⟩⟩,
  ⟨9,[3,0,11,2,4,8,10,12],⟨[2,8,10,18,20,32,34,36],node1554⟩⟩,
  ⟨10,[2,4,8,0,11,12,3,9],⟨[1,3,6,7,9,11,17,31],node1861⟩⟩,
  ⟨11,[3,4,0,9,10,12,2,8],⟨[1,2,6,7,8,10,16,30],node1876⟩⟩,
  ⟨12,[4,0,10,11,2,3,8,9],⟨[1,5,6,7,14,15,28,29],node1883⟩⟩]

def table7 : List Fee := [
  ⟨0,[3,4,9,11,12],⟨[3,4,9,11,12],node28⟩⟩,
  ⟨1,[0,3,4,9,11,12],⟨[4,11,12,21,23,24],(.leaf 0)⟩⟩,
  ⟨2,[0,3,4,9,11,12],⟨[3,9,11,19,21,23],(.leaf 0)⟩⟩,
  ⟨3,[0,9,11,4,12],⟨[2,3,4,10,22],node1886⟩⟩,
  ⟨4,[0,11,12,3,9],⟨[1,3,4,7,17],node1633⟩⟩,
  ⟨5,[0,3,4,9,11,12],⟨[12,23,24,37,39,40],(.leaf 0)⟩⟩,
  ⟨6,[0,3,4,9,11,12],⟨[11,21,23,35,37,39],(.leaf 0)⟩⟩,
  ⟨7,[3,0,9,11,4,12],⟨[4,10,11,12,22,38],(.leaf 0)⟩⟩,
  ⟨8,[0,3,4,9,11,12],⟨[9,19,21,33,35,37],(.leaf 0)⟩⟩,
  ⟨9,[3,0,11,4,12],⟨[2,8,10,20,36],node1640⟩⟩,
  ⟨10,[4,0,11,12,3,9],⟨[3,7,9,11,17,31],(.leaf 0)⟩⟩,
  ⟨11,[3,4,0,9,12],⟨[1,2,6,7,10],node1899⟩⟩,
  ⟨12,[4,0,11,3,9],⟨[1,5,7,15,29],node1640⟩⟩]

def menu (z : Pt) : List Fee :=
  if z == (-1, -1) then table0 else
  if z == (-1, 0) then table1 else
  if z == (-1, 1) then table2 else
  if z == (0, -1) then table3 else
  if z == (0, 1) then table4 else
  if z == (1, -1) then table5 else
  if z == (1, 0) then table6 else
  if z == (1, 1) then table7 else
  D33.bills

structure Extra where
  src : ℤ
  dst : ℤ
  link : Edge

private def set0_0 : List Extra := [
  ⟨0,1,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],566376⟩⟩⟩,
  ⟨0,1,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,true)],2269056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,true),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],2269056⟩⟩⟩,
  ⟨0,1,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,true),(34,false),(36,false),(38,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,true),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],566376⟩⟩⟩,
  ⟨0,1,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,true),(34,false),(36,false),(38,true)],2471040⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,true),(17,true),(19,false),(21,false),(23,true),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],2471040⟩⟩⟩,
  ⟨0,1,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,true),(34,false),(36,true),(38,false)],771744⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,true),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,true),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],771744⟩⟩⟩,
  ⟨0,1,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,true),(28,false),(30,false),(32,true),(34,false),(36,false),(38,false)],358128⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,true),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,true)],358128⟩⟩⟩,
  ⟨0,1,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],566376⟩⟩⟩,
  ⟨0,1,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,true)],2269056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,true),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],2269056⟩⟩⟩,
  ⟨0,1,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,true),(35,false),(37,false),(39,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,true),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],566376⟩⟩⟩,
  ⟨0,1,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,true),(35,false),(37,false),(39,true)],2471040⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,true),(18,false),(20,false),(22,true),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],2471040⟩⟩⟩,
  ⟨0,1,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,true),(35,false),(37,true),(39,false)],771744⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,true),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,true),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],771744⟩⟩⟩,
  ⟨0,1,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,true),(29,false),(31,false),(33,true),(35,false),(37,false),(39,false)],358128⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,true),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,true)],358128⟩⟩⟩,
  ⟨0,1,⟨34,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,true),(38,false)],718080⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,true),(15,false),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],718080⟩⟩⟩,
  ⟨0,1,⟨34,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,true),(12,false),(16,false),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,true),(38,false)],718080⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,true),(15,false),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,true),(35,false),(37,false)],718080⟩⟩⟩,
  ⟨0,1,⟨35,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,true),(39,false)],718080⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,true),(14,false),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],718080⟩⟩⟩,
  ⟨0,1,⟨35,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,true),(11,false),(12,false),(17,false),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,true),(39,false)],718080⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,true),(14,false),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,true),(34,false),(36,false)],718080⟩⟩⟩,
  ⟨0,2,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],2633016⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],2633016⟩⟩⟩,
  ⟨0,2,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,true),(40,false)],158232⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,true),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],158232⟩⟩⟩]
private def set0_18 : List Extra := [
  ⟨0,2,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,true),(38,false),(39,false),(40,true)],1852056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,true),(21,false),(23,true),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],1852056⟩⟩⟩,
  ⟨0,2,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,true),(22,true),(23,false),(24,false),(34,true),(36,false),(37,false),(38,false),(39,true),(40,false)],105616⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,true),(17,false),(19,false),(21,true),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,true)],105616⟩⟩⟩,
  ⟨0,2,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],2633016⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],2633016⟩⟩⟩,
  ⟨0,2,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,true),(39,false),(40,false)],158232⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,true),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],158232⟩⟩⟩,
  ⟨0,2,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,true),(37,false),(38,false),(39,false),(40,true)],1852056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,true),(20,false),(22,true),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],1852056⟩⟩⟩,
  ⟨0,2,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,false),(22,false),(23,true),(24,false),(35,true),(36,false),(37,false),(38,true),(39,false),(40,false)],105616⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,true),(18,false),(20,true),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,true)],105616⟩⟩⟩,
  ⟨0,2,⟨36,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,true),(20,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,true),(37,false),(38,true),(39,false),(40,false)],565272⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,true),(13,false),(14,true),(15,false),(17,false),(19,false),(21,false),(25,false),(26,false),(27,false),(28,false),(29,true),(31,false),(33,false),(35,false),(37,false)],565272⟩⟩⟩,
  ⟨0,2,⟨37,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,true),(21,false),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(36,false),(37,true),(38,false),(39,true),(40,false)],565272⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,true),(13,false),(14,false),(15,true),(16,false),(18,false),(20,false),(25,false),(26,false),(27,false),(28,true),(29,false),(30,false),(32,false),(34,false),(36,false)],565272⟩⟩⟩,
  ⟨0,3,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,true),(22,false),(23,false),(24,false),(34,false),(36,false),(37,true),(38,true),(39,false),(40,false)],2474784⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false),(31,true)],2474784⟩⟩⟩,
  ⟨0,3,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,true),(22,false),(23,false),(24,false),(35,false),(36,true),(37,false),(38,false),(39,true),(40,false)],2474784⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,true)],2474784⟩⟩⟩,
  ⟨1,0,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,true),(36,false)],2728344⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],2728344⟩⟩⟩,
  ⟨1,0,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,true),(34,false),(36,false)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],946536⟩⟩⟩,
  ⟨1,0,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,true),(26,false),(28,false),(30,false),(32,false),(34,true),(36,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,true)],392928⟩⟩⟩,
  ⟨1,0,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,true),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,true),(36,false)],253560⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,false),(33,true),(35,false),(37,false),(39,false)],253560⟩⟩⟩,
  ⟨1,0,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,true),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,true),(34,false),(36,false)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,true),(35,false),(37,false),(39,false)],946536⟩⟩⟩,
  ⟨1,0,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,true),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,true),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,true),(34,false),(36,false)],50568⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,true),(35,false),(37,true),(39,false)],50568⟩⟩⟩,
  ⟨1,0,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,true),(37,false)],2728344⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],2728344⟩⟩⟩,
  ⟨1,0,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,true),(35,false),(37,false)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,true),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],946536⟩⟩⟩]
private def set0_36 : List Extra := [
  ⟨1,0,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,true),(27,false),(29,false),(31,false),(33,false),(35,true),(37,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,true)],392928⟩⟩⟩,
  ⟨1,0,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,true),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,true),(37,false)],253560⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,false),(32,true),(34,false),(36,false),(38,false)],253560⟩⟩⟩,
  ⟨1,0,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,true),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,true),(35,false),(37,false)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,true),(22,false),(23,false),(24,false),(28,false),(30,false),(32,true),(34,false),(36,false),(38,false)],946536⟩⟩⟩,
  ⟨1,0,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,true),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,true),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,true),(35,false),(37,false)],50568⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,true),(22,false),(23,false),(24,false),(28,false),(30,false),(32,true),(34,false),(36,true),(38,false)],50568⟩⟩⟩,
  ⟨1,0,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,true),(14,false),(16,false),(18,false),(20,true),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],3156408⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,true),(29,false),(31,false),(33,false),(35,true),(37,true),(39,false)],3156408⟩⟩⟩,
  ⟨1,0,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,true),(14,false),(16,false),(18,false),(20,true),(26,false),(28,false),(30,true),(32,false),(34,false),(36,true)],2161128⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,true),(29,false),(31,false),(33,false),(35,true),(37,true),(39,true)],2161128⟩⟩⟩,
  ⟨1,0,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,true),(14,false),(16,false),(18,true),(20,false),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],987360⟩,⟨[(0,true),(3,false),(4,true),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,true),(39,false)],987360⟩⟩⟩,
  ⟨1,0,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,true),(15,false),(17,false),(19,false),(21,true),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],3156408⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,true),(28,false),(30,false),(32,false),(34,true),(36,true),(38,false)],3156408⟩⟩⟩,
  ⟨1,0,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,true),(15,false),(17,false),(19,false),(21,true),(27,false),(29,false),(31,true),(33,false),(35,false),(37,true)],2161128⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,true),(28,false),(30,false),(32,false),(34,true),(36,true),(38,true)],2161128⟩⟩⟩,
  ⟨1,0,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,true),(15,false),(17,false),(19,true),(21,false),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],987360⟩,⟨[(0,true),(2,false),(4,true),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,true),(38,false)],987360⟩⟩⟩,
  ⟨1,1,⟨18,⟨[(0,true),(1,true),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(14,false),(16,false),(18,true),(20,true),(22,false),(28,false),(30,false),(32,false),(34,false),(36,false)],966240⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(11,true),(15,false),(17,false),(19,true),(21,false),(23,false),(29,false),(31,true),(33,false),(35,false),(37,false)],966240⟩⟩⟩,
  ⟨1,1,⟨19,⟨[(0,true),(1,true),(2,false),(3,false),(4,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,true),(21,true),(23,false),(29,false),(31,false),(33,false),(35,false),(37,false)],966240⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,true),(14,false),(16,false),(18,true),(20,false),(22,false),(28,false),(30,true),(32,false),(34,false),(36,false)],966240⟩⟩⟩,
  ⟨1,2,⟨34,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,true),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,false),(38,true)],449592⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,true),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,false),(35,false),(37,true)],449592⟩⟩⟩,
  ⟨1,2,⟨34,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,true),(16,true),(18,false),(20,false),(22,true),(28,false),(30,false),(32,false),(34,true),(36,false),(38,true)],129360⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,true),(17,false),(19,false),(21,true),(27,false),(29,false),(31,true),(33,false),(35,true),(37,true)],129360⟩⟩⟩,
  ⟨1,2,⟨34,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],708264⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,false),(27,false),(29,true),(31,true),(33,false),(35,false),(37,false)],708264⟩⟩⟩,
  ⟨1,2,⟨35,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,true),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,false),(39,true)],449592⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,true),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,false),(34,false),(36,true)],449592⟩⟩⟩,
  ⟨1,2,⟨35,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,true),(17,true),(19,false),(21,false),(23,true),(29,false),(31,false),(33,false),(35,true),(37,false),(39,true)],129360⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,true),(16,false),(18,false),(20,true),(26,false),(28,false),(30,true),(32,false),(34,true),(36,true)],129360⟩⟩⟩,
  ⟨1,2,⟨35,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],708264⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,false),(26,false),(28,true),(30,true),(32,false),(34,false),(36,false)],708264⟩⟩⟩]
private def set0_54 : List Extra := [
  ⟨1,3,⟨12,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,false),(35,true),(36,true),(37,false),(38,false),(39,false),(40,false)],647112⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false),(31,true)],647112⟩⟩⟩,
  ⟨1,3,⟨12,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,true),(35,false),(36,false),(37,true),(38,false),(39,false),(40,false)],647112⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,true),(31,false)],647112⟩⟩⟩,
  ⟨1,3,⟨12,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,true),(22,false),(23,false),(24,false),(34,true),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],330312⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,true),(25,false),(26,false),(27,false),(28,false),(29,false),(30,true),(31,false)],330312⟩⟩⟩,
  ⟨1,3,⟨12,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,true),(21,false),(22,false),(23,false),(24,false),(34,false),(35,true),(36,false),(37,false),(38,false),(39,false),(40,false)],330312⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,true),(17,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false),(31,true)],330312⟩⟩⟩,
  ⟨1,3,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,true),(36,false),(37,false),(38,false),(39,true),(40,false)],28712⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,true),(17,false),(19,false),(21,true),(23,false),(25,false),(26,true),(27,false),(28,false),(29,false),(31,false)],28712⟩⟩⟩,
  ⟨1,3,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,true),(36,false),(37,false),(38,true),(39,false),(40,false)],28712⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,true),(18,false),(20,true),(22,false),(25,false),(26,false),(27,true),(28,false),(29,false),(30,false)],28712⟩⟩⟩,
  ⟨2,0,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,true)],613824⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],613824⟩⟩⟩,
  ⟨2,0,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,false),(28,false),(29,true),(30,true)],1666944⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,true),(20,true),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],1666944⟩⟩⟩,
  ⟨2,0,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,true),(22,false),(25,false),(26,false),(27,false),(28,false),(29,true),(30,true)],67832⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,true),(20,true),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,true),(39,false),(40,false)],67832⟩⟩⟩,
  ⟨2,0,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,true),(20,true),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],525792⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,true),(37,false),(38,true),(39,false),(40,false)],525792⟩⟩⟩,
  ⟨2,0,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,true)],613824⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,true),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],613824⟩⟩⟩,
  ⟨2,0,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,false),(27,false),(28,true),(29,false),(31,true)],1666944⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,true),(20,false),(21,true),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],1666944⟩⟩⟩,
  ⟨2,0,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,true),(23,false),(25,false),(26,false),(27,false),(28,true),(29,false),(31,true)],67832⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,true),(20,false),(21,true),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,true),(40,false)],67832⟩⟩⟩,
  ⟨2,0,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,true),(21,true),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],525792⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,true),(38,false),(39,true),(40,false)],525792⟩⟩⟩,
  ⟨2,0,⟨28,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,true),(13,false),(14,false),(15,true),(16,false),(18,true),(20,false),(25,false),(26,false),(27,false),(28,true),(29,false),(30,false),(32,false),(34,false),(36,false)],258408⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,true),(21,false),(22,true),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(36,false),(37,true),(38,false),(39,true),(40,false)],258408⟩⟩⟩,
  ⟨2,0,⟨29,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,true),(13,false),(14,true),(15,false),(17,false),(19,true),(21,false),(25,false),(26,false),(27,false),(28,false),(29,true),(31,false),(33,false),(35,false),(37,false)],258408⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,true),(20,false),(22,false),(23,true),(24,false),(28,false),(30,false),(32,false),(34,false),(36,true),(37,false),(38,true),(39,false),(40,false)],258408⟩⟩⟩,
  ⟨2,1,⟨6,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,true),(7,false),(8,false),(9,false),(10,false),(11,true),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,false),(28,false),(29,true),(30,false),(31,false),(32,true),(34,false),(36,false),(38,false)],81840⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,true),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,false),(24,false),(27,false),(29,false),(31,true),(33,false),(34,true),(35,false),(36,false),(37,true),(38,false),(39,false),(40,false)],81840⟩⟩⟩,
  ⟨2,1,⟨7,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,true),(8,false),(9,false),(10,true),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,false),(27,false),(28,true),(29,false),(30,false),(31,false),(33,true),(35,false),(37,false),(39,false)],81840⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,true),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,false),(23,false),(24,false),(26,false),(28,false),(30,true),(32,false),(34,false),(35,true),(36,true),(37,false),(38,false),(39,false),(40,false)],81840⟩⟩⟩]
private def set0_72 : List Extra := [
  ⟨2,1,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,true),(30,false),(32,false),(34,true),(36,false)],495888⟩,⟨[(0,true),(1,true),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],495888⟩⟩⟩,
  ⟨2,1,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,true),(31,false),(33,false),(35,true),(37,false)],495888⟩,⟨[(0,true),(1,true),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],495888⟩⟩⟩,
  ⟨2,1,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,true),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,false),(34,true),(36,false)],534816⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,true),(17,true),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],534816⟩⟩⟩,
  ⟨2,1,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,true),(16,false),(18,false),(20,true),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],640432⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,true),(19,false),(21,false),(23,true),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],640432⟩⟩⟩,
  ⟨2,1,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,true),(14,false),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],247944⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,true),(39,false)],247944⟩⟩⟩,
  ⟨2,1,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,true),(14,true),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],534816⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,true),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,true),(39,false)],534816⟩⟩⟩,
  ⟨2,1,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,true),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,false),(35,true),(37,false)],534816⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,true),(16,true),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],534816⟩⟩⟩,
  ⟨2,1,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,true),(17,false),(19,false),(21,true),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],640432⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,true),(18,false),(20,false),(22,true),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],640432⟩⟩⟩,
  ⟨2,1,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,true),(15,false),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],247944⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,true),(38,false)],247944⟩⟩⟩,
  ⟨2,1,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,true),(15,true),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],534816⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,true),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,true),(38,false)],534816⟩⟩⟩,
  ⟨2,3,⟨34,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,true),(12,false),(16,false),(18,false),(20,false),(22,false),(28,false),(30,true),(32,false),(34,true),(36,false),(38,false)],578472⟩,⟨[(0,true),(1,false),(3,false),(5,true),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,true),(35,false),(37,false)],578472⟩⟩⟩,
  ⟨2,3,⟨35,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,true),(11,false),(12,false),(17,false),(19,false),(21,false),(23,false),(29,false),(31,true),(33,false),(35,true),(37,false),(39,false)],578472⟩,⟨[(0,true),(1,false),(2,false),(5,true),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,true),(34,false),(36,false)],578472⟩⟩⟩,
  ⟨3,0,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],28712⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,true),(22,true),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],28712⟩⟩⟩,
  ⟨3,0,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,true),(10,false),(13,false),(14,false),(15,true),(16,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,true)],1030704⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,true),(22,false),(23,false),(24,false),(35,false),(36,true),(37,false),(38,true),(39,true),(40,false)],1030704⟩⟩⟩,
  ⟨3,0,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,true),(13,false),(14,false),(15,false),(16,true),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],228696⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,false),(22,true),(23,false),(24,false),(35,false),(36,false),(37,true),(38,false),(39,true),(40,true)],228696⟩⟩⟩,
  ⟨3,0,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(17,true),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],28712⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,true),(22,false),(23,true),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],28712⟩⟩⟩,
  ⟨3,0,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,true),(11,false),(13,false),(14,true),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false),(31,true)],1030704⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,true),(22,false),(23,false),(24,false),(34,false),(36,false),(37,true),(38,true),(39,true),(40,false)],1030704⟩⟩⟩,
  ⟨3,0,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,true),(13,false),(14,false),(15,false),(17,true),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],228696⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,false),(22,false),(23,true),(24,false),(34,false),(36,true),(37,false),(38,true),(39,false),(40,true)],228696⟩⟩⟩]
private def set0_90 : List Extra := [
  ⟨3,1,⟨5,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,true),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,true),(31,false)],121440⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,true),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],121440⟩⟩⟩,
  ⟨3,1,⟨5,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,true),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false),(31,true)],121440⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,false),(35,true),(36,false),(37,false),(38,true),(39,false),(40,false)],121440⟩⟩⟩,
  ⟨3,1,⟨5,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,true),(11,true),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false),(31,false)],980976⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,false),(35,false),(36,false),(37,false),(38,true),(39,true),(40,false)],980976⟩⟩⟩,
  ⟨3,1,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,true),(28,true),(29,false),(30,false)],56358⟩,⟨[(0,true),(1,false),(2,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],56358⟩⟩⟩,
  ⟨3,1,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,true),(25,false),(26,false),(27,true),(28,false),(29,false),(30,false)],2474784⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,true)],2474784⟩⟩⟩,
  ⟨3,1,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,true),(22,false),(25,false),(26,false),(27,true),(28,false),(29,false),(30,false)],839520⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,true),(39,false),(40,false)],839520⟩⟩⟩,
  ⟨3,1,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,true),(18,false),(20,false),(22,true),(25,false),(26,false),(27,true),(28,false),(29,false),(30,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,true),(36,false),(37,false),(38,false),(39,false),(40,true)],392928⟩⟩⟩,
  ⟨3,1,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,true),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,true),(28,false),(29,false),(30,false)],1045566⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],1045566⟩⟩⟩,
  ⟨3,1,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,true),(27,false),(28,false),(29,true),(31,false)],56358⟩,⟨[(0,true),(1,false),(2,false),(3,true),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],56358⟩⟩⟩,
  ⟨3,1,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,true),(25,false),(26,true),(27,false),(28,false),(29,false),(31,false)],2474784⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,true)],2474784⟩⟩⟩,
  ⟨3,1,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,true),(23,false),(25,false),(26,true),(27,false),(28,false),(29,false),(31,false)],839520⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,true),(40,false)],839520⟩⟩⟩,
  ⟨3,1,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,true),(17,false),(19,false),(21,false),(23,true),(25,false),(26,true),(27,false),(28,false),(29,false),(31,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,true),(36,false),(37,false),(38,false),(39,false),(40,true)],392928⟩⟩⟩,
  ⟨3,1,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,true),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,true),(27,false),(28,false),(29,false),(31,false)],1045566⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],1045566⟩⟩⟩,
  ⟨3,2,⟨30,⟨[(0,true),(1,false),(2,false),(5,true),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,true),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],647112⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,true),(29,false),(31,true),(33,false),(35,true),(37,false),(39,false)],647112⟩⟩⟩,
  ⟨3,2,⟨30,⟨[(0,true),(1,false),(2,false),(5,true),(6,false),(7,false),(8,false),(10,true),(14,false),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],882504⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,false),(29,false),(31,true),(33,false),(35,true),(37,true),(39,false)],882504⟩⟩⟩,
  ⟨3,2,⟨30,⟨[(0,true),(1,false),(2,false),(5,true),(6,false),(7,true),(8,false),(10,true),(14,false),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],1575288⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,false),(29,false),(31,true),(33,true),(35,true),(37,true),(39,false)],1575288⟩⟩⟩,
  ⟨3,2,⟨31,⟨[(0,true),(1,false),(3,false),(5,true),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,true),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],647112⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,true),(28,false),(30,true),(32,false),(34,true),(36,false),(38,false)],647112⟩⟩⟩,
  ⟨3,2,⟨31,⟨[(0,true),(1,false),(3,false),(5,true),(6,false),(7,false),(9,false),(11,true),(15,false),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],882504⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,false),(28,false),(30,true),(32,false),(34,true),(36,true),(38,false)],882504⟩⟩⟩]
private def set0_108 : List Extra := [
  ⟨3,2,⟨31,⟨[(0,true),(1,false),(3,false),(5,true),(6,true),(7,false),(9,false),(11,true),(15,false),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],1575288⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,false),(28,false),(30,true),(32,true),(34,true),(36,true),(38,false)],1575288⟩⟩⟩,
  ⟨3,3,⟨8,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,false),(34,false),(36,true),(38,false)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,true),(15,false),(17,false),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],432960⟩⟩⟩,
  ⟨3,3,⟨8,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,true),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,false),(34,false),(36,true),(38,false)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,true),(15,false),(17,false),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,true),(35,false),(37,false),(39,false)],432960⟩⟩⟩,
  ⟨3,3,⟨9,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,false),(35,false),(37,true),(39,false)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,true),(14,false),(16,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],432960⟩⟩⟩,
  ⟨3,3,⟨9,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,false),(35,false),(37,true),(39,false)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,true),(14,false),(16,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,true),(34,false),(36,false),(38,false)],432960⟩⟩⟩]
def transfers0 : List Extra := [set0_0,set0_18,set0_36,set0_54,set0_72,set0_90,set0_108].flatten

private def set1_0 : List Extra := [
  ⟨0,1,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],566376⟩⟩⟩,
  ⟨0,1,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,true),(34,false),(36,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],566376⟩⟩⟩,
  ⟨0,1,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,true),(30,false),(32,true),(34,false),(36,false)],771744⟩,⟨[(0,true),(1,true),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],771744⟩⟩⟩,
  ⟨0,1,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,false),(34,false),(36,false)],2269056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],2269056⟩⟩⟩,
  ⟨0,1,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,true),(34,false),(36,false)],2471040⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,true),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],2471040⟩⟩⟩,
  ⟨0,1,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,true),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,true),(34,false),(36,false)],358128⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,true),(22,false),(23,false),(24,false),(29,true),(31,false),(33,false),(35,false),(37,false),(39,false)],358128⟩⟩⟩,
  ⟨0,1,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],566376⟩⟩⟩,
  ⟨0,1,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,true),(35,false),(37,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,true),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],566376⟩⟩⟩,
  ⟨0,1,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,true),(31,false),(33,true),(35,false),(37,false)],771744⟩,⟨[(0,true),(1,true),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,true),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],771744⟩⟩⟩,
  ⟨0,1,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,false),(35,false),(37,false)],2269056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],2269056⟩⟩⟩,
  ⟨0,1,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,true),(35,false),(37,false)],2471040⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,true),(21,true),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],2471040⟩⟩⟩,
  ⟨0,1,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,true),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,true),(35,false),(37,false)],358128⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,true),(22,false),(23,false),(24,false),(28,true),(30,false),(32,false),(34,false),(36,false),(38,false)],358128⟩⟩⟩,
  ⟨0,1,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,false),(26,false),(28,true),(30,true),(32,false),(34,false),(36,false)],718080⟩,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],718080⟩⟩⟩,
  ⟨0,1,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,false),(14,false),(16,false),(18,false),(20,false),(26,false),(28,true),(30,true),(32,false),(34,false),(36,false)],718080⟩,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,false),(29,false),(31,false),(33,true),(35,true),(37,false),(39,false)],718080⟩⟩⟩,
  ⟨0,1,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,false),(27,false),(29,true),(31,true),(33,false),(35,false),(37,false)],718080⟩,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],718080⟩⟩⟩,
  ⟨0,1,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,false),(27,false),(29,true),(31,true),(33,false),(35,false),(37,false)],718080⟩,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,false),(28,false),(30,false),(32,true),(34,true),(36,false),(38,false)],718080⟩⟩⟩,
  ⟨0,2,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],2633016⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],2633016⟩⟩⟩,
  ⟨0,2,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,true),(28,false),(29,false),(30,false)],158232⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],158232⟩⟩⟩]
private def set1_18 : List Extra := [
  ⟨0,2,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,true),(26,false),(27,false),(28,false),(29,true),(30,false)],1852056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,true),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],1852056⟩⟩⟩,
  ⟨0,2,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,true),(18,false),(20,false),(22,false),(25,false),(26,false),(27,true),(28,false),(29,false),(30,true)],105616⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,true),(21,false),(22,false),(23,true),(24,false),(35,true),(36,false),(37,false),(38,false),(39,false),(40,false)],105616⟩⟩⟩,
  ⟨0,2,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],2633016⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],2633016⟩⟩⟩,
  ⟨0,2,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,true),(27,false),(28,false),(29,false),(31,false)],158232⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],158232⟩⟩⟩,
  ⟨0,2,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,true),(26,false),(27,false),(28,true),(29,false),(31,false)],1852056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,true),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],1852056⟩⟩⟩,
  ⟨0,2,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,true),(17,false),(19,false),(21,false),(23,false),(25,false),(26,true),(27,false),(28,false),(29,false),(31,true)],105616⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,true),(22,true),(23,false),(24,false),(34,true),(36,false),(37,false),(38,false),(39,false),(40,false)],105616⟩⟩⟩,
  ⟨0,2,⟨28,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,false),(18,true),(20,false),(25,false),(26,true),(27,false),(28,true),(29,false),(30,false),(32,false),(34,false),(36,false)],565272⟩,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(22,true),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(36,false),(37,true),(38,false),(39,false),(40,false)],565272⟩⟩⟩,
  ⟨0,2,⟨29,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,false),(19,true),(21,false),(25,false),(26,false),(27,true),(28,false),(29,true),(31,false),(33,false),(35,false),(37,false)],565272⟩,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,false),(23,true),(24,false),(28,false),(30,false),(32,false),(34,false),(36,true),(37,false),(38,false),(39,false),(40,false)],565272⟩⟩⟩,
  ⟨0,3,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(25,false),(26,true),(27,false),(28,false),(29,true),(30,false)],2474784⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,false),(22,true),(23,false),(24,false),(35,true),(36,false),(37,false),(38,false),(39,true),(40,false)],2474784⟩⟩⟩,
  ⟨0,3,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,true),(25,false),(26,false),(27,true),(28,true),(29,false),(31,false)],2474784⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,false),(22,false),(23,true),(24,false),(34,true),(36,false),(37,false),(38,true),(39,false),(40,false)],2474784⟩⟩⟩,
  ⟨1,0,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,true),(34,false),(36,false),(38,false)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,true),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],946536⟩⟩⟩,
  ⟨1,0,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,true),(32,false),(34,false),(36,false),(38,false)],2728344⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],2728344⟩⟩⟩,
  ⟨1,0,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,true),(22,false),(23,false),(24,false),(28,false),(30,false),(32,true),(34,false),(36,false),(38,false)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,true),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,true),(35,false),(37,false)],946536⟩⟩⟩,
  ⟨1,0,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,true),(22,false),(23,false),(24,false),(28,false),(30,true),(32,false),(34,false),(36,false),(38,false)],253560⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,true),(35,false),(37,false)],253560⟩⟩⟩,
  ⟨1,0,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,true),(32,false),(34,false),(36,false),(38,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,false),(35,false),(37,false)],392928⟩⟩⟩,
  ⟨1,0,⟨20,⟨[(0,true),(1,true),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,true),(22,false),(23,false),(24,false),(28,false),(30,false),(32,true),(34,false),(36,false),(38,false)],50568⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,true),(17,true),(19,false),(21,false),(23,false),(27,false),(29,true),(31,false),(33,true),(35,false),(37,false)],50568⟩⟩⟩,
  ⟨1,0,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,true),(35,false),(37,false),(39,false)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,true),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],946536⟩⟩⟩,
  ⟨1,0,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,false),(39,false)],2728344⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],2728344⟩⟩⟩]
private def set1_36 : List Extra := [
  ⟨1,0,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,true),(35,false),(37,false),(39,false)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,true),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,true),(34,false),(36,false)],946536⟩⟩⟩,
  ⟨1,0,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,true),(22,false),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,false),(39,false)],253560⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,true),(34,false),(36,false)],253560⟩⟩⟩,
  ⟨1,0,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,false),(39,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,false),(34,false),(36,false)],392928⟩⟩⟩,
  ⟨1,0,⟨21,⟨[(0,true),(1,true),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,true),(35,false),(37,false),(39,false)],50568⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,true),(18,false),(20,false),(22,false),(26,false),(28,true),(30,false),(32,true),(34,false),(36,false)],50568⟩⟩⟩,
  ⟨1,0,⟨34,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,false),(12,false),(16,false),(18,true),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],987360⟩,⟨[(0,true),(1,true),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,false),(27,false),(29,true),(31,true),(33,false),(35,false),(37,false)],987360⟩⟩⟩,
  ⟨1,0,⟨34,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,false),(12,false),(16,true),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],3156408⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,true),(17,false),(19,false),(21,false),(27,false),(29,true),(31,true),(33,false),(35,false),(37,false)],3156408⟩⟩⟩,
  ⟨1,0,⟨34,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,false),(12,false),(16,true),(18,false),(20,false),(22,false),(28,true),(30,false),(32,false),(34,true),(36,false),(38,false)],2161128⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,true),(17,false),(19,false),(21,false),(27,true),(29,true),(31,true),(33,false),(35,false),(37,false)],2161128⟩⟩⟩,
  ⟨1,0,⟨35,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,false),(11,false),(12,false),(17,false),(19,true),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],987360⟩,⟨[(0,true),(1,true),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,false),(26,false),(28,true),(30,true),(32,false),(34,false),(36,false)],987360⟩⟩⟩,
  ⟨1,0,⟨35,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,false),(11,false),(12,false),(17,true),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],3156408⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,true),(16,false),(18,false),(20,false),(26,false),(28,true),(30,true),(32,false),(34,false),(36,false)],3156408⟩⟩⟩,
  ⟨1,0,⟨35,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,false),(11,false),(12,false),(17,true),(19,false),(21,false),(23,false),(29,true),(31,false),(33,false),(35,true),(37,false),(39,false)],2161128⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,true),(16,false),(18,false),(20,false),(26,true),(28,true),(30,true),(32,false),(34,false),(36,false)],2161128⟩⟩⟩,
  ⟨1,1,⟨18,⟨[(0,true),(1,false),(2,false),(3,false),(4,true),(6,false),(8,false),(10,false),(14,false),(16,true),(18,true),(20,false),(22,false),(28,false),(30,false),(32,false),(34,false),(36,false)],966240⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,true),(9,false),(11,false),(15,false),(17,false),(19,true),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,false)],966240⟩⟩⟩,
  ⟨1,1,⟨19,⟨[(0,true),(1,false),(2,false),(3,false),(4,true),(7,false),(9,false),(11,false),(15,false),(17,true),(19,true),(21,false),(23,false),(29,false),(31,false),(33,false),(35,false),(37,false)],966240⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,true),(8,false),(10,false),(14,false),(16,false),(18,true),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,false)],966240⟩⟩⟩,
  ⟨1,2,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,true),(26,true),(28,false),(30,true),(32,false),(34,false),(36,false)],449592⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,true),(29,true),(31,false),(33,false),(35,true),(37,false),(39,false)],449592⟩⟩⟩,
  ⟨1,2,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,true),(14,false),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],708264⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,true),(39,false)],708264⟩⟩⟩,
  ⟨1,2,⟨30,⟨[(0,true),(1,false),(2,false),(5,true),(6,false),(7,false),(8,false),(10,false),(14,true),(16,false),(18,false),(20,true),(26,true),(28,false),(30,true),(32,false),(34,false),(36,false)],129360⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,true),(19,false),(21,false),(23,true),(29,true),(31,true),(33,false),(35,true),(37,false),(39,false)],129360⟩⟩⟩,
  ⟨1,2,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,true),(27,true),(29,false),(31,true),(33,false),(35,false),(37,false)],449592⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,true),(28,true),(30,false),(32,false),(34,true),(36,false),(38,false)],449592⟩⟩⟩,
  ⟨1,2,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,true),(15,false),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],708264⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,true),(38,false)],708264⟩⟩⟩,
  ⟨1,2,⟨31,⟨[(0,true),(1,false),(3,false),(5,true),(6,false),(7,false),(9,false),(11,false),(15,true),(17,false),(19,false),(21,true),(27,true),(29,false),(31,true),(33,false),(35,false),(37,false)],129360⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,true),(18,false),(20,false),(22,true),(28,true),(30,true),(32,false),(34,true),(36,false),(38,false)],129360⟩⟩⟩]
private def set1_54 : List Extra := [
  ⟨1,3,⟨5,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,false),(29,true),(30,true),(31,false)],647112⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,true),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],647112⟩⟩⟩,
  ⟨1,3,⟨5,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,true),(29,false),(30,false),(31,true)],647112⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,false),(35,true),(36,false),(37,false),(38,false),(39,false),(40,false)],647112⟩⟩⟩,
  ⟨1,3,⟨5,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,true),(25,false),(26,false),(27,false),(28,false),(29,false),(30,true),(31,false)],330312⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,true),(22,false),(23,false),(24,false),(34,true),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],330312⟩⟩⟩,
  ⟨1,3,⟨5,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,true),(17,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false),(31,true)],330312⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,true),(21,false),(22,false),(23,false),(24,false),(34,false),(35,true),(36,false),(37,false),(38,false),(39,false),(40,false)],330312⟩⟩⟩,
  ⟨1,3,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,true),(22,false),(25,false),(26,false),(27,true),(28,false),(29,false),(30,true)],28712⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,true),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,true),(39,false),(40,false)],28712⟩⟩⟩,
  ⟨1,3,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,true),(23,false),(25,false),(26,true),(27,false),(28,false),(29,false),(31,true)],28712⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,true),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,true),(40,false)],28712⟩⟩⟩,
  ⟨2,0,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,true),(36,false),(37,false),(38,false),(39,false),(40,false)],613824⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,true),(17,false),(19,false),(21,false),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],613824⟩⟩⟩,
  ⟨2,0,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,true),(36,false),(37,true),(38,false),(39,false),(40,false)],1666944⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,true),(17,false),(19,true),(21,false),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],1666944⟩⟩⟩,
  ⟨2,0,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,true),(36,false),(37,true),(38,false),(39,false),(40,false)],67832⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,true),(17,false),(19,true),(21,false),(23,false),(25,false),(26,true),(27,false),(28,false),(29,false),(31,false)],67832⟩⟩⟩,
  ⟨2,0,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,true),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],525792⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,true),(27,false),(28,true),(29,false),(31,false)],525792⟩⟩⟩,
  ⟨2,0,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,true),(36,false),(37,false),(38,false),(39,false),(40,false)],613824⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,true),(18,false),(20,false),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],613824⟩⟩⟩,
  ⟨2,0,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,true),(36,true),(37,false),(38,false),(39,false),(40,false)],1666944⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,true),(18,true),(20,false),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],1666944⟩⟩⟩,
  ⟨2,0,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,true),(36,true),(37,false),(38,false),(39,false),(40,false)],67832⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,true),(18,true),(20,false),(22,false),(25,false),(26,false),(27,true),(28,false),(29,false),(30,false)],67832⟩⟩⟩,
  ⟨2,0,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,true),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],525792⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,true),(28,false),(29,true),(30,false)],525792⟩⟩⟩,
  ⟨2,0,⟨36,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,false),(12,false),(16,false),(18,true),(20,false),(22,false),(23,true),(24,false),(28,false),(30,false),(32,false),(34,false),(36,true),(37,false),(38,false),(39,false),(40,false)],258408⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(17,false),(19,true),(21,false),(25,false),(26,false),(27,true),(28,false),(29,true),(31,false),(33,false),(35,false),(37,false)],258408⟩⟩⟩,
  ⟨2,0,⟨37,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,false),(11,false),(12,false),(17,false),(19,true),(21,false),(22,true),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(36,false),(37,true),(38,false),(39,false),(40,false)],258408⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,false),(18,true),(20,false),(25,false),(26,true),(27,false),(28,true),(29,false),(30,false),(32,false),(34,false),(36,false)],258408⟩⟩⟩,
  ⟨2,1,⟨10,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,true),(8,false),(9,false),(10,true),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,false),(23,false),(24,false),(26,false),(28,false),(30,false),(32,true),(34,false),(35,false),(36,false),(37,true),(38,false),(39,false),(40,false)],81840⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,true),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,false),(27,false),(28,false),(29,true),(30,true),(31,false),(33,false),(35,true),(37,false),(39,false)],81840⟩⟩⟩,
  ⟨2,1,⟨11,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,true),(7,false),(8,false),(9,false),(10,false),(11,true),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,false),(24,false),(27,false),(29,false),(31,false),(33,true),(34,false),(35,false),(36,true),(37,false),(38,false),(39,false),(40,false)],81840⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,true),(7,false),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,false),(28,true),(29,false),(30,false),(31,true),(32,false),(34,true),(36,false),(38,false)],81840⟩⟩⟩]
private def set1_72 : List Extra := [
  ⟨2,1,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,true),(32,false),(34,false),(36,true),(38,false)],495888⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,true),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],495888⟩⟩⟩,
  ⟨2,1,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,true),(39,false)],495888⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,true),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],495888⟩⟩⟩,
  ⟨2,1,⟨34,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,true),(28,false),(30,true),(32,false),(34,true),(36,false),(38,false)],534816⟩,⟨[(0,true),(1,false),(3,false),(5,true),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,true),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],534816⟩⟩⟩,
  ⟨2,1,⟨34,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,true),(18,false),(20,false),(22,true),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],640432⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,true),(17,false),(19,false),(21,true),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],640432⟩⟩⟩,
  ⟨2,1,⟨34,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],247944⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,false),(27,false),(29,true),(31,true),(33,false),(35,false),(37,false)],247944⟩⟩⟩,
  ⟨2,1,⟨34,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,true),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],534816⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,true),(27,false),(29,true),(31,true),(33,false),(35,false),(37,false)],534816⟩⟩⟩,
  ⟨2,1,⟨35,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,true),(29,false),(31,true),(33,false),(35,true),(37,false),(39,false)],534816⟩,⟨[(0,true),(1,false),(2,false),(5,true),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,true),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],534816⟩⟩⟩,
  ⟨2,1,⟨35,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,true),(19,false),(21,false),(23,true),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],640432⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,true),(16,false),(18,false),(20,true),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],640432⟩⟩⟩,
  ⟨2,1,⟨35,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],247944⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,false),(26,false),(28,true),(30,true),(32,false),(34,false),(36,false)],247944⟩⟩⟩,
  ⟨2,1,⟨35,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,true),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],534816⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,true),(26,false),(28,true),(30,true),(32,false),(34,false),(36,false)],534816⟩⟩⟩,
  ⟨2,3,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,false),(14,false),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,false),(34,true),(36,false)],578472⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,true),(17,false),(19,false),(21,false),(23,false),(29,false),(31,false),(33,true),(35,true),(37,false),(39,false)],578472⟩⟩⟩,
  ⟨2,3,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,false),(35,true),(37,false)],578472⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,true),(16,false),(18,false),(20,false),(22,false),(28,false),(30,false),(32,true),(34,true),(36,false),(38,false)],578472⟩⟩⟩,
  ⟨3,0,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,true),(22,false),(23,true),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],28712⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(17,true),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],28712⟩⟩⟩,
  ⟨3,0,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,true),(10,false),(11,false),(12,false),(20,false),(22,false),(23,true),(24,false),(34,true),(36,false),(37,false),(38,true),(39,false),(40,false)],1030704⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,true),(25,false),(26,true),(27,true),(28,true),(29,false),(31,false)],1030704⟩⟩⟩,
  ⟨3,0,⟨38,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,true),(12,false),(20,true),(22,false),(23,false),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],228696⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(17,false),(25,true),(26,false),(27,true),(28,false),(29,true),(31,false)],228696⟩⟩⟩,
  ⟨3,0,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,true),(22,true),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],28712⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],28712⟩⟩⟩,
  ⟨3,0,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,true),(10,false),(11,false),(12,false),(21,false),(22,true),(23,false),(24,false),(35,true),(36,false),(37,false),(38,false),(39,true),(40,false)],1030704⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(25,false),(26,true),(27,true),(28,false),(29,true),(30,false)],1030704⟩⟩⟩,
  ⟨3,0,⟨39,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,true),(11,false),(12,false),(21,true),(22,false),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],228696⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,false),(25,true),(26,true),(27,false),(28,true),(29,false),(30,false)],228696⟩⟩⟩]
private def set1_90 : List Extra := [
  ⟨3,1,⟨12,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,true),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,true),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],121440⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false),(30,true),(31,false)],121440⟩⟩⟩,
  ⟨3,1,⟨12,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,true),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,false),(35,true),(36,false),(37,false),(38,false),(39,false),(40,false)],121440⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false),(31,true)],121440⟩⟩⟩,
  ⟨3,1,⟨12,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,true),(7,true),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],980976⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,true),(27,true),(28,false),(29,false),(30,false),(31,false)],980976⟩⟩⟩,
  ⟨3,1,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,true),(37,false),(38,false),(39,true),(40,false)],56358⟩,⟨[(0,true),(1,false),(2,true),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,true),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],56358⟩⟩⟩,
  ⟨3,1,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,true),(40,false)],839520⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,true),(23,false),(25,false),(26,true),(27,false),(28,false),(29,false),(31,false)],839520⟩⟩⟩,
  ⟨3,1,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,true),(40,false)],2474784⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,true),(23,false),(25,true),(26,false),(27,false),(28,false),(29,false),(31,false)],2474784⟩⟩⟩,
  ⟨3,1,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(21,true),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,true),(40,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,true),(23,false),(25,true),(26,false),(27,false),(28,false),(29,false),(31,true)],392928⟩⟩⟩,
  ⟨3,1,⟨22,⟨[(0,true),(1,true),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,true),(40,false)],1045566⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,true),(23,false),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],1045566⟩⟩⟩,
  ⟨3,1,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,true),(38,true),(39,false),(40,false)],56358⟩,⟨[(0,true),(1,false),(2,false),(3,true),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,true),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],56358⟩⟩⟩,
  ⟨3,1,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,true),(39,false),(40,false)],839520⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,true),(22,false),(25,false),(26,false),(27,true),(28,false),(29,false),(30,false)],839520⟩⟩⟩,
  ⟨3,1,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,true),(39,false),(40,false)],2474784⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,true),(22,false),(25,true),(26,false),(27,false),(28,false),(29,false),(30,false)],2474784⟩⟩⟩,
  ⟨3,1,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,true),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,true),(39,false),(40,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,true),(22,false),(25,true),(26,false),(27,false),(28,false),(29,false),(30,true)],392928⟩⟩⟩,
  ⟨3,1,⟨23,⟨[(0,true),(1,true),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,true),(39,false),(40,false)],1045566⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,true),(22,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],1045566⟩⟩⟩,
  ⟨3,2,⟨34,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,true),(16,true),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],647112⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,true),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,false),(35,true),(37,false)],647112⟩⟩⟩,
  ⟨3,2,⟨34,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,false),(12,true),(16,false),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],882504⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,false),(27,false),(29,true),(31,true),(33,false),(35,true),(37,false)],882504⟩⟩⟩,
  ⟨3,2,⟨34,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,true),(12,true),(16,false),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],1575288⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,false),(27,false),(29,true),(31,true),(33,true),(35,true),(37,false)],1575288⟩⟩⟩,
  ⟨3,2,⟨35,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,true),(17,true),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],647112⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,true),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,false),(34,true),(36,false)],647112⟩⟩⟩,
  ⟨3,2,⟨35,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,false),(11,false),(12,true),(17,false),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],882504⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,false),(26,false),(28,true),(30,true),(32,false),(34,true),(36,false)],882504⟩⟩⟩]
private def set1_108 : List Extra := [
  ⟨3,2,⟨35,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,true),(11,false),(12,true),(17,false),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],1575288⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,false),(26,false),(28,true),(30,true),(32,true),(34,true),(36,false)],1575288⟩⟩⟩,
  ⟨3,3,⟨8,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,false),(28,true),(30,false),(32,false),(34,false),(36,false),(38,true)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,true)],432960⟩⟩⟩,
  ⟨3,3,⟨8,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,true),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,false),(28,true),(30,false),(32,false),(34,false),(36,false),(38,true)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,true),(35,false),(37,false),(39,true)],432960⟩⟩⟩,
  ⟨3,3,⟨9,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,false),(29,true),(31,false),(33,false),(35,false),(37,false),(39,true)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,true)],432960⟩⟩⟩,
  ⟨3,3,⟨9,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,false),(29,true),(31,false),(33,false),(35,false),(37,false),(39,true)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,true),(34,false),(36,false),(38,true)],432960⟩⟩⟩]
def transfers1 : List Extra := [set1_0,set1_18,set1_36,set1_54,set1_72,set1_90,set1_108].flatten

private def set2_0 : List Extra := [
  ⟨0,1,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],566376⟩⟩⟩,
  ⟨0,1,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,true)],2269056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,true),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],2269056⟩⟩⟩,
  ⟨0,1,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,true),(26,false),(27,false),(28,false),(29,false),(31,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],566376⟩⟩⟩,
  ⟨0,1,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,true),(26,false),(27,false),(28,false),(29,false),(31,true)],2471040⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(21,true),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],2471040⟩⟩⟩,
  ⟨0,1,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,true),(26,false),(27,false),(28,false),(29,true),(31,false)],771744⟩,⟨[(0,true),(1,false),(2,false),(3,true),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],771744⟩⟩⟩,
  ⟨0,1,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,true),(21,false),(23,false),(25,true),(26,false),(27,false),(28,false),(29,false),(31,false)],358128⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,true),(38,false),(39,false),(40,false)],358128⟩⟩⟩,
  ⟨0,1,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],566376⟩⟩⟩,
  ⟨0,1,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,true)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,true),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],566376⟩⟩⟩,
  ⟨0,1,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,true),(38,false),(39,false),(40,true)],771744⟩,⟨[(0,true),(1,false),(2,false),(3,true),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,true),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],771744⟩⟩⟩,
  ⟨0,1,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,true),(36,false),(37,false),(38,false),(39,false),(40,false)],2269056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,true),(18,false),(20,false),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],2269056⟩⟩⟩,
  ⟨0,1,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,true),(36,false),(37,false),(38,false),(39,false),(40,true)],2471040⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,true),(18,false),(20,false),(22,true),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],2471040⟩⟩⟩,
  ⟨0,1,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,true),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,true)],358128⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,true),(25,false),(26,false),(27,false),(28,false),(29,true),(30,false)],358128⟩⟩⟩,
  ⟨0,1,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,true),(31,false)],718080⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,true),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],718080⟩⟩⟩,
  ⟨0,1,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,true),(13,false),(14,false),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,true),(31,false)],718080⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,true),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,true)],718080⟩⟩⟩,
  ⟨0,1,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,true),(38,false),(39,true),(40,false)],718080⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,false),(13,false),(14,false),(15,false),(16,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],718080⟩⟩⟩,
  ⟨0,1,⟨39,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,false),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,true),(38,false),(39,true),(40,false)],718080⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,false),(13,false),(14,false),(15,false),(16,false),(25,true),(26,true),(27,false),(28,false),(29,false),(30,false)],718080⟩⟩⟩,
  ⟨0,2,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],2633016⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],2633016⟩⟩⟩,
  ⟨0,2,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,true),(37,false)],158232⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],158232⟩⟩⟩]
private def set2_18 : List Extra := [
  ⟨0,2,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,true),(35,false),(37,true)],1852056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,true),(22,false),(23,false),(24,true),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],1852056⟩⟩⟩,
  ⟨0,2,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,true),(27,true),(29,false),(31,false),(33,false),(35,true),(37,false)],105616⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,true)],105616⟩⟩⟩,
  ⟨0,2,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],2633016⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],2633016⟩⟩⟩,
  ⟨0,2,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,false),(39,false)],158232⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],158232⟩⟩⟩,
  ⟨0,2,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,true),(31,false),(33,true),(35,false),(37,false),(39,false)],1852056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,true),(14,false),(15,false),(16,true),(17,true),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],1852056⟩⟩⟩,
  ⟨0,2,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,false),(39,true)],105616⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,true),(26,true),(28,false),(30,false),(32,false),(34,false),(36,false)],105616⟩⟩⟩,
  ⟨0,2,⟨29,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,true),(14,false),(15,false),(17,false),(19,false),(21,false),(25,false),(26,false),(27,false),(28,false),(29,true),(31,true),(33,false),(35,false),(37,false)],565272⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,true),(12,false),(16,true),(18,false),(20,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,true),(37,false),(38,false),(39,false),(40,false)],565272⟩⟩⟩,
  ⟨0,2,⟨37,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(22,false),(23,false),(24,true),(29,false),(31,false),(33,false),(35,true),(36,false),(37,true),(38,false),(39,false),(40,false)],565272⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,false),(13,false),(14,false),(15,false),(16,false),(18,false),(20,true),(25,false),(26,false),(27,false),(28,true),(29,false),(30,false),(32,false),(34,false),(36,false)],565272⟩⟩⟩,
  ⟨0,3,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,true),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,false),(35,false),(37,true)],2474784⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,true),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,false),(38,true)],2474784⟩⟩⟩,
  ⟨0,3,⟨35,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,true),(29,true),(31,false),(33,false),(35,true),(37,false),(39,false)],2474784⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,true),(26,true),(28,false),(30,true),(32,false),(34,false),(36,false)],2474784⟩⟩⟩,
  ⟨1,0,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,true),(28,false),(29,false),(30,false)],2728344⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],2728344⟩⟩⟩,
  ⟨1,0,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,true),(26,false),(27,false),(28,false),(29,false),(30,false)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],946536⟩⟩⟩,
  ⟨1,0,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,true),(25,false),(26,false),(27,true),(28,false),(29,false),(30,false)],253560⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,true)],253560⟩⟩⟩,
  ⟨1,0,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,true),(25,true),(26,false),(27,false),(28,false),(29,false),(30,false)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,true)],946536⟩⟩⟩,
  ⟨1,0,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,true),(18,false),(20,false),(22,false),(25,false),(26,false),(27,true),(28,false),(29,false),(30,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,true),(36,false),(37,false),(38,false),(39,false),(40,false)],392928⟩⟩⟩,
  ⟨1,0,⟨14,⟨[(0,true),(1,false),(2,false),(3,true),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,true),(25,true),(26,false),(27,false),(28,false),(29,false),(30,false)],50568⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,true),(38,false),(39,false),(40,true)],50568⟩⟩⟩,
  ⟨1,0,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,true)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,true),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],946536⟩⟩⟩,
  ⟨1,0,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,true),(40,false)],2728344⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,true),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],2728344⟩⟩⟩]
private def set2_36 : List Extra := [
  ⟨1,0,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,true),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,true),(40,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,true),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,true)],392928⟩⟩⟩,
  ⟨1,0,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,true)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,true),(25,true),(26,false),(27,false),(28,false),(29,false),(31,false)],946536⟩⟩⟩,
  ⟨1,0,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,true),(40,false)],253560⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,true),(23,false),(25,true),(26,false),(27,false),(28,false),(29,false),(31,false)],253560⟩⟩⟩,
  ⟨1,0,⟨22,⟨[(0,true),(1,false),(2,false),(3,true),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,true)],50568⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,true),(25,true),(26,false),(27,false),(28,false),(29,true),(31,false)],50568⟩⟩⟩,
  ⟨1,0,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,false),(13,false),(14,false),(15,true),(16,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],3156408⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,true),(22,false),(23,false),(24,false),(35,false),(36,false),(37,true),(38,false),(39,true),(40,false)],3156408⟩⟩⟩,
  ⟨1,0,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,false),(13,false),(14,false),(15,true),(16,false),(25,false),(26,true),(27,false),(28,false),(29,true),(30,false)],2161128⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,true),(22,false),(23,false),(24,false),(35,true),(36,false),(37,true),(38,false),(39,true),(40,false)],2161128⟩⟩⟩,
  ⟨1,0,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,false),(13,true),(14,false),(15,false),(16,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],987360⟩,⟨[(0,true),(3,true),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,true),(38,false),(39,true),(40,false)],987360⟩⟩⟩,
  ⟨1,0,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,true),(12,false),(20,false),(22,false),(23,false),(24,true),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],987360⟩,⟨[(0,true),(1,false),(3,true),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,true),(31,false)],987360⟩⟩⟩,
  ⟨1,0,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,true),(12,false),(20,false),(22,false),(23,true),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],3156408⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,true),(25,false),(26,false),(27,true),(28,false),(29,true),(31,false)],3156408⟩⟩⟩,
  ⟨1,0,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,true),(12,false),(20,false),(22,false),(23,true),(24,false),(34,false),(36,false),(37,true),(38,true),(39,false),(40,false)],2161128⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,true),(25,false),(26,false),(27,true),(28,false),(29,true),(31,true)],2161128⟩⟩⟩,
  ⟨1,1,⟨13,⟨[(0,true),(1,false),(2,true),(3,false),(4,false),(5,false),(6,false),(7,false),(13,true),(14,false),(15,true),(16,false),(17,false),(25,false),(26,false),(27,false),(28,false),(29,false)],966240⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(10,false),(11,true),(12,false),(20,false),(21,false),(22,false),(23,false),(24,true),(36,false),(37,false),(38,true),(39,false),(40,false)],966240⟩⟩⟩,
  ⟨1,1,⟨24,⟨[(0,true),(1,false),(2,true),(3,false),(4,false),(10,false),(11,false),(12,false),(20,false),(21,false),(22,false),(23,true),(24,true),(36,false),(37,false),(38,false),(39,false),(40,false)],966240⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,true),(13,true),(14,false),(15,false),(16,false),(17,false),(25,false),(26,true),(27,false),(28,false),(29,false)],966240⟩⟩⟩,
  ⟨1,2,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false),(31,true)],449592⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,true),(22,false),(23,false),(24,false),(34,false),(36,false),(37,true),(38,true),(39,false),(40,false)],449592⟩⟩⟩,
  ⟨1,2,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,true),(11,false),(13,false),(14,true),(15,false),(17,true),(25,false),(26,false),(27,true),(28,false),(29,false),(31,true)],129360⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,true),(22,false),(23,true),(24,false),(34,false),(36,false),(37,true),(38,true),(39,true),(40,false)],129360⟩⟩⟩,
  ⟨1,2,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],708264⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,true),(37,false),(38,true),(39,false),(40,false)],708264⟩⟩⟩,
  ⟨1,2,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,false),(22,true),(23,false),(24,false),(35,true),(36,false),(37,false),(38,false),(39,true),(40,false)],449592⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(25,false),(26,true),(27,false),(28,false),(29,true),(30,false)],449592⟩⟩⟩,
  ⟨1,2,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,true),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],708264⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,false),(25,false),(26,true),(27,false),(28,true),(29,false),(30,false)],708264⟩⟩⟩,
  ⟨1,2,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,true),(10,false),(11,false),(12,false),(21,true),(22,true),(23,false),(24,false),(35,true),(36,false),(37,false),(38,false),(39,true),(40,false)],129360⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(25,false),(26,true),(27,true),(28,false),(29,true),(30,false)],129360⟩⟩⟩]
private def set2_54 : List Extra := [
  ⟨1,3,⟨9,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,false),(29,true),(31,false),(33,false),(35,false),(37,false),(39,true)],647112⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,true)],647112⟩⟩⟩,
  ⟨1,3,⟨9,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,false),(35,false),(37,true),(39,false)],647112⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,true),(14,false),(16,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],647112⟩⟩⟩,
  ⟨1,3,⟨9,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,true),(27,true),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],330312⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,true),(26,true),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],330312⟩⟩⟩,
  ⟨1,3,⟨9,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,true)],330312⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,true)],330312⟩⟩⟩,
  ⟨1,3,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,false),(35,true),(37,false)],28712⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,true),(32,false),(34,false),(36,false),(38,false)],28712⟩⟩⟩,
  ⟨1,3,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,false),(39,true)],28712⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,true),(26,false),(28,false),(30,false),(32,false),(34,true),(36,false)],28712⟩⟩⟩,
  ⟨2,0,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,false),(34,false),(36,false)],613824⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],613824⟩⟩⟩,
  ⟨2,0,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,false),(34,false),(36,true)],1666944⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,true),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],1666944⟩⟩⟩,
  ⟨2,0,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,false),(34,false),(36,true)],67832⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,true),(29,false),(31,true),(33,false),(35,false),(37,false),(39,false)],67832⟩⟩⟩,
  ⟨2,0,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,true),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],525792⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,true),(31,true),(33,false),(35,false),(37,false),(39,false)],525792⟩⟩⟩,
  ⟨2,0,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,true)],613824⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,true),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],613824⟩⟩⟩,
  ⟨2,0,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,true),(30,false),(32,false),(34,false),(36,false),(38,true)],1666944⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,true),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,true),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],1666944⟩⟩⟩,
  ⟨2,0,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,true),(30,false),(32,false),(34,false),(36,false),(38,true)],67832⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,true),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,true),(27,false),(29,false),(31,false),(33,false),(35,true),(37,false)],67832⟩⟩⟩,
  ⟨2,0,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,true),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],525792⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,true),(37,true)],525792⟩⟩⟩,
  ⟨2,0,⟨28,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,false),(13,true),(14,false),(15,false),(16,false),(18,false),(20,true),(25,false),(26,false),(27,false),(28,true),(29,false),(30,false),(32,false),(34,false),(36,false)],258408⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,true),(19,false),(21,false),(22,false),(23,false),(24,true),(29,false),(31,false),(33,false),(35,true),(36,false),(37,true),(38,false),(39,false),(40,false)],258408⟩⟩⟩,
  ⟨2,0,⟨36,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,true),(12,false),(16,true),(18,false),(20,false),(22,false),(23,false),(24,true),(28,false),(30,false),(32,false),(34,false),(36,true),(37,false),(38,false),(39,false),(40,false)],258408⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,true),(14,false),(15,false),(17,false),(19,false),(21,true),(25,false),(26,false),(27,false),(28,false),(29,true),(31,true),(33,false),(35,false),(37,false)],258408⟩⟩⟩,
  ⟨2,1,⟨6,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,true),(7,false),(8,false),(9,false),(10,false),(11,true),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,true),(26,false),(27,false),(28,false),(29,false),(30,false),(31,false),(32,false),(34,false),(36,true),(38,false)],81840⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,true),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,false),(24,false),(27,true),(29,false),(31,false),(33,false),(34,false),(35,false),(36,false),(37,true),(38,true),(39,false),(40,false)],81840⟩⟩⟩,
  ⟨2,1,⟨10,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,true),(8,false),(9,false),(10,true),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,false),(23,false),(24,false),(26,false),(28,true),(30,false),(32,false),(34,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,true)],81840⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,true),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,true),(27,false),(28,false),(29,true),(30,false),(31,false),(33,false),(35,false),(37,false),(39,true)],81840⟩⟩⟩]
private def set2_72 : List Extra := [
  ⟨2,1,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,true),(28,true),(29,false),(30,false)],495888⟩,⟨[(0,true),(1,false),(2,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,true),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],495888⟩⟩⟩,
  ⟨2,1,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,true),(37,false),(38,false),(39,true),(40,false)],495888⟩,⟨[(0,true),(1,false),(2,true),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,true),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],495888⟩⟩⟩,
  ⟨2,1,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(25,false),(26,true),(27,true),(28,false),(29,false),(30,false)],534816⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,true),(10,false),(11,false),(12,false),(21,false),(22,true),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],534816⟩⟩⟩,
  ⟨2,1,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],640432⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,true),(22,true),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],640432⟩⟩⟩,
  ⟨2,1,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,false),(13,false),(14,false),(15,false),(16,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],247944⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,true),(38,false),(39,true),(40,false)],247944⟩⟩⟩,
  ⟨2,1,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],534816⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,false),(22,true),(23,false),(24,false),(35,false),(36,false),(37,true),(38,false),(39,true),(40,false)],534816⟩⟩⟩,
  ⟨2,1,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,true),(22,false),(23,false),(24,false),(34,false),(36,false),(37,false),(38,true),(39,true),(40,false)],534816⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,true),(11,false),(13,false),(14,true),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],534816⟩⟩⟩,
  ⟨2,1,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,true),(22,false),(23,true),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],640432⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(17,true),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],640432⟩⟩⟩,
  ⟨2,1,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,true),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],247944⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,true),(31,false)],247944⟩⟩⟩,
  ⟨2,1,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,true),(12,false),(20,true),(22,false),(23,false),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],534816⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,true),(31,false)],534816⟩⟩⟩,
  ⟨2,3,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,true),(13,false),(14,false),(15,false),(17,false),(25,false),(26,true),(27,true),(28,false),(29,false),(31,false)],578472⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,true),(10,false),(11,false),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,true)],578472⟩⟩⟩,
  ⟨2,3,⟨39,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,false),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,false),(38,true),(39,true),(40,false)],578472⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,true),(10,false),(13,false),(14,false),(15,false),(16,false),(25,true),(26,true),(27,false),(28,false),(29,false),(30,false)],578472⟩⟩⟩,
  ⟨3,0,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,true),(16,false),(18,false),(20,true),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],28712⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,true),(19,false),(21,false),(23,true),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],28712⟩⟩⟩,
  ⟨3,0,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,true),(14,true),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],228696⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,true),(19,false),(21,false),(23,false),(29,false),(31,false),(33,true),(35,true),(37,true),(39,false)],228696⟩⟩⟩,
  ⟨3,0,⟨30,⟨[(0,true),(1,false),(2,false),(5,true),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,true),(26,true),(28,false),(30,true),(32,false),(34,false),(36,false)],1030704⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,false),(19,false),(21,false),(23,true),(29,true),(31,true),(33,false),(35,true),(37,false),(39,false)],1030704⟩⟩⟩,
  ⟨3,0,⟨34,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,true),(18,false),(20,false),(22,true),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],28712⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,true),(17,false),(19,false),(21,true),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],28712⟩⟩⟩,
  ⟨3,0,⟨34,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,true),(16,true),(18,false),(20,false),(22,false),(28,false),(30,false),(32,false),(34,true),(36,false),(38,true)],1030704⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,true),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,false),(35,true),(37,true)],1030704⟩⟩⟩,
  ⟨3,0,⟨34,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,true),(12,false),(16,false),(18,false),(20,false),(22,true),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],228696⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,true),(27,false),(29,true),(31,true),(33,true),(35,false),(37,false)],228696⟩⟩⟩]
private def set2_90 : List Extra := [
  ⟨3,1,⟨8,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,true),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],121440⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],121440⟩⟩⟩,
  ⟨3,1,⟨8,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,true),(8,true),(9,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,true)],121440⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false),(39,true)],121440⟩⟩⟩,
  ⟨3,1,⟨8,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,true),(8,true),(9,false),(10,false),(11,true),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],980976⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,false),(29,false),(31,true),(33,false),(35,true),(37,false),(39,false)],980976⟩⟩⟩,
  ⟨3,1,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,true),(30,false),(32,false),(34,true),(36,false)],56358⟩,⟨[(0,true),(1,true),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],56358⟩⟩⟩,
  ⟨3,1,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,true),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,true),(36,false)],2474784⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,false),(33,true),(35,false),(37,false),(39,false)],2474784⟩⟩⟩,
  ⟨3,1,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,true),(18,false),(20,false),(22,true),(26,false),(28,false),(30,false),(32,false),(34,true),(36,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,false),(33,true),(35,false),(37,false),(39,true)],392928⟩⟩⟩,
  ⟨3,1,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,true),(36,false)],839520⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,false),(39,false)],839520⟩⟩⟩,
  ⟨3,1,⟨16,⟨[(0,true),(1,false),(2,false),(3,true),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,true),(36,false)],1045566⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],1045566⟩⟩⟩,
  ⟨3,1,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,true),(32,false),(34,false),(36,true),(38,false)],56358⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,true),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],56358⟩⟩⟩,
  ⟨3,1,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,true),(32,false),(34,false),(36,false),(38,false)],839520⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,true),(37,false)],839520⟩⟩⟩,
  ⟨3,1,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,true),(22,false),(23,false),(24,false),(28,false),(30,true),(32,false),(34,false),(36,false),(38,false)],2474784⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,true),(35,false),(37,false)],2474784⟩⟩⟩,
  ⟨3,1,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,true),(21,true),(22,false),(23,false),(24,false),(28,false),(30,true),(32,false),(34,false),(36,false),(38,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,true),(35,false),(37,false)],392928⟩⟩⟩,
  ⟨3,1,⟨20,⟨[(0,true),(1,false),(2,false),(3,true),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,true),(32,false),(34,false),(36,false),(38,false)],1045566⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],1045566⟩⟩⟩,
  ⟨3,2,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,true),(10,false),(13,false),(14,false),(15,true),(16,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],647112⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,true),(22,false),(23,false),(24,false),(35,false),(36,false),(37,false),(38,true),(39,true),(40,false)],647112⟩⟩⟩,
  ⟨3,2,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,true),(10,false),(13,false),(14,false),(15,false),(16,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],882504⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,true),(38,true),(39,true),(40,false)],882504⟩⟩⟩,
  ⟨3,2,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,true),(10,true),(13,false),(14,false),(15,false),(16,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],1575288⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,true),(38,true),(39,true),(40,true)],1575288⟩⟩⟩,
  ⟨3,2,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,true),(10,false),(11,false),(12,false),(20,false),(22,false),(23,true),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],647112⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,true),(25,false),(26,true),(27,true),(28,false),(29,false),(31,false)],647112⟩⟩⟩,
  ⟨3,2,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,true),(10,false),(11,true),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],882504⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,false),(25,false),(26,true),(27,true),(28,false),(29,true),(31,false)],882504⟩⟩⟩]
private def set2_108 : List Extra := [
  ⟨3,2,⟨38,⟨[(0,true),(2,false),(4,false),(6,true),(8,true),(10,false),(11,true),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],1575288⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,false),(25,true),(26,true),(27,true),(28,false),(29,true),(31,false)],1575288⟩⟩⟩,
  ⟨3,3,⟨5,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,false),(29,true),(30,true),(31,false)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,true),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],432960⟩⟩⟩,
  ⟨3,3,⟨5,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,false),(29,true),(30,true),(31,false)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,true),(35,false),(36,false),(37,false),(38,false),(39,false),(40,true)],432960⟩⟩⟩,
  ⟨3,3,⟨12,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,true),(35,false),(36,false),(37,true),(38,false),(39,false),(40,false)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,true),(31,false)],432960⟩⟩⟩,
  ⟨3,3,⟨12,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,true),(35,false),(36,false),(37,true),(38,false),(39,false),(40,false)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,true),(26,false),(27,false),(28,false),(29,false),(30,true),(31,false)],432960⟩⟩⟩]
def transfers2 : List Extra := [set2_0,set2_18,set2_36,set2_54,set2_72,set2_90,set2_108].flatten

private def set3_0 : List Extra := [
  ⟨0,1,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],566376⟩⟩⟩,
  ⟨0,1,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,true)],2269056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],2269056⟩⟩⟩,
  ⟨0,1,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,true),(26,false),(27,false),(28,false),(29,false),(30,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],566376⟩⟩⟩,
  ⟨0,1,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,true),(26,false),(27,false),(28,false),(29,false),(30,true)],2471040⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,true),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],2471040⟩⟩⟩,
  ⟨0,1,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,true),(26,false),(27,false),(28,true),(29,false),(30,false)],771744⟩,⟨[(0,true),(1,false),(2,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,false)],771744⟩⟩⟩,
  ⟨0,1,⟨14,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,true),(20,false),(22,false),(25,true),(26,false),(27,false),(28,false),(29,false),(30,false)],358128⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,true),(37,false),(38,false),(39,false),(40,false)],358128⟩⟩⟩,
  ⟨0,1,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],566376⟩⟩⟩,
  ⟨0,1,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,true)],566376⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,true),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],566376⟩⟩⟩,
  ⟨0,1,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,true),(37,false),(38,false),(39,false),(40,true)],771744⟩,⟨[(0,true),(1,false),(2,true),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,true),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],771744⟩⟩⟩,
  ⟨0,1,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,true),(36,false),(37,false),(38,false),(39,false),(40,false)],2269056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,true),(17,false),(19,false),(21,false),(23,false),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],2269056⟩⟩⟩,
  ⟨0,1,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,true),(36,false),(37,false),(38,false),(39,false),(40,true)],2471040⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,true),(17,false),(19,false),(21,false),(23,true),(25,false),(26,false),(27,false),(28,false),(29,false),(31,false)],2471040⟩⟩⟩,
  ⟨0,1,⟨22,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,true),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,true)],358128⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,true),(25,false),(26,false),(27,false),(28,true),(29,false),(31,false)],358128⟩⟩⟩,
  ⟨0,1,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,false),(25,false),(26,true),(27,false),(28,true),(29,false),(30,false)],718080⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,true),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],718080⟩⟩⟩,
  ⟨0,1,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,true),(13,false),(14,false),(15,false),(16,false),(25,false),(26,true),(27,false),(28,true),(29,false),(30,false)],718080⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,true),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,true)],718080⟩⟩⟩,
  ⟨0,1,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,true),(37,false),(38,true),(39,false),(40,false)],718080⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],718080⟩⟩⟩,
  ⟨0,1,⟨38,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,false),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,true),(37,false),(38,true),(39,false),(40,false)],718080⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,false),(25,true),(26,false),(27,true),(28,false),(29,false),(31,false)],718080⟩⟩⟩,
  ⟨0,2,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],2633016⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],2633016⟩⟩⟩,
  ⟨0,2,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,true),(36,false)],158232⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],158232⟩⟩⟩]
private def set3_18 : List Extra := [
  ⟨0,2,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,true),(34,false),(36,true)],1852056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,true),(22,false),(23,false),(24,true),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],1852056⟩⟩⟩,
  ⟨0,2,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,true),(26,true),(28,false),(30,false),(32,false),(34,true),(36,false)],105616⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,true)],105616⟩⟩⟩,
  ⟨0,2,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],2633016⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],2633016⟩⟩⟩,
  ⟨0,2,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,true),(32,false),(34,false),(36,false),(38,false)],158232⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],158232⟩⟩⟩,
  ⟨0,2,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,true),(30,false),(32,true),(34,false),(36,false),(38,false)],1852056⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,true),(14,false),(15,false),(16,true),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],1852056⟩⟩⟩,
  ⟨0,2,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,true),(32,false),(34,false),(36,false),(38,true)],105616⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,true),(27,true),(29,false),(31,false),(33,false),(35,false),(37,false)],105616⟩⟩⟩,
  ⟨0,2,⟨28,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,true),(14,false),(15,false),(16,false),(18,false),(20,false),(25,false),(26,false),(27,false),(28,true),(29,false),(30,true),(32,false),(34,false),(36,false)],565272⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,true),(11,false),(12,false),(17,true),(19,false),(21,false),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(36,false),(37,true),(38,false),(39,false),(40,false)],565272⟩⟩⟩,
  ⟨0,2,⟨36,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,false),(23,false),(24,true),(28,false),(30,false),(32,false),(34,true),(36,true),(37,false),(38,false),(39,false),(40,false)],565272⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,false),(19,false),(21,true),(25,false),(26,false),(27,false),(28,false),(29,true),(31,false),(33,false),(35,false),(37,false)],565272⟩⟩⟩,
  ⟨0,3,⟨30,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,true),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,false),(34,false),(36,true)],2474784⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,true),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,false),(39,true)],2474784⟩⟩⟩,
  ⟨0,3,⟨34,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,true),(28,true),(30,false),(32,false),(34,true),(36,false),(38,false)],2474784⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,true),(27,true),(29,false),(31,true),(33,false),(35,false),(37,false)],2474784⟩⟩⟩,
  ⟨1,0,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,true),(27,false),(28,false),(29,false),(31,false)],2728344⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],2728344⟩⟩⟩,
  ⟨1,0,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,true),(26,false),(27,false),(28,false),(29,false),(31,false)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],946536⟩⟩⟩,
  ⟨1,0,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,true),(25,false),(26,true),(27,false),(28,false),(29,false),(31,false)],253560⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,true)],253560⟩⟩⟩,
  ⟨1,0,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,true),(25,true),(26,false),(27,false),(28,false),(29,false),(31,false)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,true)],946536⟩⟩⟩,
  ⟨1,0,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,true),(17,false),(19,false),(21,false),(23,false),(25,false),(26,true),(27,false),(28,false),(29,false),(31,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,true),(36,false),(37,false),(38,false),(39,false),(40,false)],392928⟩⟩⟩,
  ⟨1,0,⟨15,⟨[(0,true),(1,false),(2,true),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,true),(25,true),(26,false),(27,false),(28,false),(29,false),(31,false)],50568⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,true),(37,false),(38,false),(39,false),(40,true)],50568⟩⟩⟩,
  ⟨1,0,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,true)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,true),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],946536⟩⟩⟩,
  ⟨1,0,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,true),(39,false),(40,false)],2728344⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,true),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],2728344⟩⟩⟩]
private def set3_36 : List Extra := [
  ⟨1,0,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,true),(39,false),(40,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,true),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,true)],392928⟩⟩⟩,
  ⟨1,0,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,true)],946536⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,true),(25,true),(26,false),(27,false),(28,false),(29,false),(30,false)],946536⟩⟩⟩,
  ⟨1,0,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,true),(39,false),(40,false)],253560⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,true),(22,false),(25,true),(26,false),(27,false),(28,false),(29,false),(30,false)],253560⟩⟩⟩,
  ⟨1,0,⟨23,⟨[(0,true),(1,false),(2,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,true)],50568⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,false),(22,true),(25,true),(26,false),(27,false),(28,true),(29,false),(30,false)],50568⟩⟩⟩,
  ⟨1,0,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],3156408⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,true),(22,false),(23,false),(24,false),(34,false),(36,true),(37,false),(38,true),(39,false),(40,false)],3156408⟩⟩⟩,
  ⟨1,0,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(17,false),(25,false),(26,false),(27,true),(28,true),(29,false),(31,false)],2161128⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,true),(22,false),(23,false),(24,false),(34,true),(36,true),(37,false),(38,true),(39,false),(40,false)],2161128⟩⟩⟩,
  ⟨1,0,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,false),(13,true),(14,false),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],987360⟩,⟨[(0,true),(2,true),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,true),(37,false),(38,true),(39,false),(40,false)],987360⟩⟩⟩,
  ⟨1,0,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,true),(11,false),(12,false),(21,false),(22,false),(23,false),(24,true),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],987360⟩,⟨[(0,true),(1,false),(2,true),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,false),(25,false),(26,true),(27,false),(28,true),(29,false),(30,false)],987360⟩⟩⟩,
  ⟨1,0,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,true),(11,false),(12,false),(21,false),(22,true),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],3156408⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(25,false),(26,true),(27,false),(28,true),(29,false),(30,false)],3156408⟩⟩⟩,
  ⟨1,0,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,true),(11,false),(12,false),(21,false),(22,true),(23,false),(24,false),(35,false),(36,true),(37,false),(38,false),(39,true),(40,false)],2161128⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(25,false),(26,true),(27,false),(28,true),(29,false),(30,true)],2161128⟩⟩⟩,
  ⟨1,1,⟨13,⟨[(0,true),(1,false),(2,false),(3,true),(4,false),(5,false),(6,false),(7,false),(13,true),(14,true),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,false),(29,false)],966240⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(10,true),(11,false),(12,false),(20,false),(21,false),(22,false),(23,false),(24,true),(36,false),(37,false),(38,false),(39,true),(40,false)],966240⟩⟩⟩,
  ⟨1,1,⟨24,⟨[(0,true),(1,false),(2,false),(3,true),(4,false),(10,false),(11,false),(12,false),(20,false),(21,false),(22,true),(23,false),(24,true),(36,false),(37,false),(38,false),(39,false),(40,false)],966240⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,true),(7,false),(13,true),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false)],966240⟩⟩⟩,
  ⟨1,2,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,true)],449592⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,true),(22,false),(23,false),(24,false),(35,false),(36,true),(37,false),(38,false),(39,true),(40,false)],449592⟩⟩⟩,
  ⟨1,2,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,true),(10,false),(13,false),(14,false),(15,true),(16,true),(25,false),(26,true),(27,false),(28,false),(29,false),(30,true)],129360⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,true),(22,true),(23,false),(24,false),(35,false),(36,true),(37,false),(38,true),(39,true),(40,false)],129360⟩⟩⟩,
  ⟨1,2,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,true),(8,false),(10,false),(13,false),(14,false),(15,false),(16,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],708264⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,true),(38,false),(39,true),(40,false)],708264⟩⟩⟩,
  ⟨1,2,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,false),(22,false),(23,true),(24,false),(34,true),(36,false),(37,false),(38,true),(39,false),(40,false)],449592⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,true),(25,false),(26,false),(27,true),(28,true),(29,false),(31,false)],449592⟩⟩⟩,
  ⟨1,2,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,true),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],708264⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,true),(31,false)],708264⟩⟩⟩,
  ⟨1,2,⟨38,⟨[(0,true),(2,false),(4,false),(6,false),(8,true),(10,false),(11,false),(12,false),(20,true),(22,false),(23,true),(24,false),(34,true),(36,false),(37,false),(38,true),(39,false),(40,false)],129360⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(17,true),(25,false),(26,true),(27,true),(28,true),(29,false),(31,false)],129360⟩⟩⟩]
private def set3_54 : List Extra := [
  ⟨1,3,⟨8,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,false),(28,true),(30,false),(32,false),(34,false),(36,false),(38,true)],647112⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,true)],647112⟩⟩⟩,
  ⟨1,3,⟨8,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,false),(34,false),(36,true),(38,false)],647112⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,true),(15,false),(17,false),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],647112⟩⟩⟩,
  ⟨1,3,⟨8,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,true),(26,true),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],330312⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,true),(27,true),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],330312⟩⟩⟩,
  ⟨1,3,⟨8,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,true)],330312⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,true)],330312⟩⟩⟩,
  ⟨1,3,⟨16,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,false),(34,true),(36,false)],28712⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,false),(39,false)],28712⟩⟩⟩,
  ⟨1,3,⟨20,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,true),(32,false),(34,false),(36,false),(38,true)],28712⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,true),(27,false),(29,false),(31,false),(33,false),(35,true),(37,false)],28712⟩⟩⟩,
  ⟨2,0,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,false),(35,false),(37,false)],613824⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],613824⟩⟩⟩,
  ⟨2,0,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,false),(35,false),(37,true)],1666944⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,true),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],1666944⟩⟩⟩,
  ⟨2,0,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,false),(35,false),(37,true)],67832⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,true),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,true),(28,false),(30,true),(32,false),(34,false),(36,false),(38,false)],67832⟩⟩⟩,
  ⟨2,0,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,true),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false)],525792⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,false),(24,false),(28,true),(30,true),(32,false),(34,false),(36,false),(38,false)],525792⟩⟩⟩,
  ⟨2,0,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,true)],613824⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,true),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],613824⟩⟩⟩,
  ⟨2,0,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,true),(31,false),(33,false),(35,false),(37,false),(39,true)],1666944⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,true),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,true),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],1666944⟩⟩⟩,
  ⟨2,0,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,true),(31,false),(33,false),(35,false),(37,false),(39,true)],67832⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,true),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,true),(26,false),(28,false),(30,false),(32,false),(34,true),(36,false)],67832⟩⟩⟩,
  ⟨2,0,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,true),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],525792⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,true),(36,true)],525792⟩⟩⟩,
  ⟨2,0,⟨29,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,false),(13,true),(14,false),(15,false),(17,false),(19,false),(21,true),(25,false),(26,false),(27,false),(28,false),(29,true),(31,false),(33,false),(35,false),(37,false)],258408⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,true),(18,false),(20,false),(22,false),(23,false),(24,true),(28,false),(30,false),(32,false),(34,true),(36,true),(37,false),(38,false),(39,false),(40,false)],258408⟩⟩⟩,
  ⟨2,0,⟨37,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,true),(11,false),(12,false),(17,true),(19,false),(21,false),(22,false),(23,false),(24,true),(29,false),(31,false),(33,false),(35,false),(36,false),(37,true),(38,false),(39,false),(40,false)],258408⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,true),(14,false),(15,false),(16,false),(18,false),(20,true),(25,false),(26,false),(27,false),(28,true),(29,false),(30,true),(32,false),(34,false),(36,false)],258408⟩⟩⟩,
  ⟨2,1,⟨7,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,true),(8,false),(9,false),(10,true),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(19,false),(21,false),(23,false),(25,true),(26,false),(27,false),(28,false),(29,false),(30,false),(31,false),(33,false),(35,false),(37,true),(39,false)],81840⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,true),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(21,false),(22,false),(23,false),(24,false),(26,true),(28,false),(30,false),(32,false),(34,false),(35,false),(36,true),(37,false),(38,false),(39,true),(40,false)],81840⟩⟩⟩,
  ⟨2,1,⟨11,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,true),(7,false),(8,false),(9,false),(10,false),(11,true),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,false),(24,false),(27,false),(29,true),(31,false),(33,false),(34,false),(35,false),(36,false),(37,false),(38,false),(39,false),(40,true)],81840⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,true),(7,false),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(18,false),(20,false),(22,false),(25,false),(26,false),(27,true),(28,true),(29,false),(30,false),(31,false),(32,false),(34,false),(36,false),(38,true)],81840⟩⟩⟩]
private def set3_72 : List Extra := [
  ⟨2,1,⟨15,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,true),(16,false),(17,false),(19,false),(21,false),(23,false),(25,false),(26,true),(27,false),(28,false),(29,true),(31,false)],495888⟩,⟨[(0,true),(1,false),(2,false),(3,true),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,true),(18,false),(20,false),(21,false),(22,true),(23,false),(24,false),(34,false),(36,false),(37,false),(38,false),(39,false),(40,false)],495888⟩⟩⟩,
  ⟨2,1,⟨23,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,false),(22,false),(23,true),(24,false),(35,false),(36,false),(37,true),(38,true),(39,false),(40,false)],495888⟩,⟨[(0,true),(1,false),(2,false),(3,true),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,true),(15,false),(16,false),(17,false),(18,false),(20,true),(22,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false)],495888⟩⟩⟩,
  ⟨2,1,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,true),(25,false),(26,true),(27,true),(28,false),(29,false),(31,false)],534816⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,true),(10,false),(11,false),(12,false),(20,false),(22,false),(23,true),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],534816⟩⟩⟩,
  ⟨2,1,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(17,true),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],640432⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,true),(22,false),(23,true),(24,false),(34,false),(36,false),(37,false),(38,true),(39,false),(40,false)],640432⟩⟩⟩,
  ⟨2,1,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],247944⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,true),(37,false),(38,true),(39,false),(40,false)],247944⟩⟩⟩,
  ⟨2,1,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(17,true),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],534816⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,false),(22,false),(23,true),(24,false),(34,false),(36,true),(37,false),(38,true),(39,false),(40,false)],534816⟩⟩⟩,
  ⟨2,1,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,true),(22,false),(23,false),(24,false),(35,false),(36,false),(37,false),(38,true),(39,true),(40,false)],534816⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,true),(10,false),(13,false),(14,false),(15,true),(16,false),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],534816⟩⟩⟩,
  ⟨2,1,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(21,true),(22,true),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],640432⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(25,false),(26,true),(27,false),(28,false),(29,false),(30,false)],640432⟩⟩⟩,
  ⟨2,1,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,true),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],247944⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,false),(25,false),(26,true),(27,false),(28,true),(29,false),(30,false)],247944⟩⟩⟩,
  ⟨2,1,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,true),(11,false),(12,false),(21,true),(22,false),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],534816⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,false),(25,false),(26,true),(27,false),(28,true),(29,false),(30,false)],534816⟩⟩⟩,
  ⟨2,3,⟨26,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,true),(13,false),(14,false),(15,false),(16,false),(25,false),(26,true),(27,true),(28,false),(29,false),(30,false)],578472⟩,⟨[(0,true),(3,false),(4,false),(7,false),(9,true),(10,false),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,true)],578472⟩⟩⟩,
  ⟨2,3,⟨38,⟨[(0,true),(2,false),(4,false),(6,true),(8,false),(10,false),(11,false),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,false),(37,false),(38,true),(39,true),(40,false)],578472⟩,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,true),(11,false),(13,false),(14,false),(15,false),(17,false),(25,true),(26,false),(27,true),(28,false),(29,false),(31,false)],578472⟩⟩⟩,
  ⟨3,0,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,false),(11,false),(15,true),(17,false),(19,false),(21,true),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],28712⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,true),(18,false),(20,false),(22,true),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],28712⟩⟩⟩,
  ⟨3,0,⟨31,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,false),(11,true),(15,true),(17,false),(19,false),(21,false),(27,false),(29,false),(31,true),(33,false),(35,false),(37,false)],228696⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,true),(18,false),(20,false),(22,false),(28,false),(30,false),(32,true),(34,true),(36,true),(38,false)],228696⟩⟩⟩,
  ⟨3,0,⟨31,⟨[(0,true),(1,false),(3,false),(5,true),(6,false),(7,false),(9,false),(11,false),(15,false),(17,false),(19,false),(21,true),(27,true),(29,false),(31,true),(33,false),(35,false),(37,false)],1030704⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(16,false),(18,false),(20,false),(22,true),(28,true),(30,true),(32,false),(34,true),(36,false),(38,false)],1030704⟩⟩⟩,
  ⟨3,0,⟨35,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(17,true),(19,false),(21,false),(23,true),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],28712⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,true),(16,false),(18,false),(20,true),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],28712⟩⟩⟩,
  ⟨3,0,⟨35,⟨[(0,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,true),(17,true),(19,false),(21,false),(23,false),(29,false),(31,false),(33,false),(35,true),(37,false),(39,true)],1030704⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,true),(16,false),(18,false),(20,false),(26,false),(28,false),(30,true),(32,false),(34,true),(36,true)],1030704⟩⟩⟩,
  ⟨3,0,⟨35,⟨[(0,true),(3,false),(4,false),(7,true),(9,false),(10,true),(11,false),(12,false),(17,false),(19,false),(21,false),(23,true),(29,false),(31,false),(33,false),(35,true),(37,false),(39,false)],228696⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(14,false),(16,false),(18,false),(20,true),(26,false),(28,true),(30,true),(32,true),(34,false),(36,false)],228696⟩⟩⟩]
private def set3_90 : List Extra := [
  ⟨3,1,⟨9,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,true),(10,true),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,true),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],121440⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],121440⟩⟩⟩,
  ⟨3,1,⟨9,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,true),(7,false),(8,false),(9,true),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,true)],121440⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false),(38,true)],121440⟩⟩⟩,
  ⟨3,1,⟨9,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,true),(7,false),(8,false),(9,true),(10,true),(11,false),(12,false),(15,false),(17,false),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,false),(37,false),(39,false)],980976⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,true),(32,false),(34,true),(36,false),(38,false)],980976⟩⟩⟩,
  ⟨3,1,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,true),(31,false),(33,false),(35,true),(37,false)],56358⟩,⟨[(0,true),(1,true),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,false),(32,false),(34,false),(36,false),(38,false)],56358⟩⟩⟩,
  ⟨3,1,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,true),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,true),(37,false)],2474784⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,false),(32,true),(34,false),(36,false),(38,false)],2474784⟩⟩⟩,
  ⟨3,1,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,true),(17,true),(19,false),(21,false),(23,true),(27,false),(29,false),(31,false),(33,false),(35,true),(37,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,false),(32,true),(34,false),(36,false),(38,true)],392928⟩⟩⟩,
  ⟨3,1,⟨17,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,true),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,true),(37,false)],839520⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,true),(32,false),(34,false),(36,false),(38,false)],839520⟩⟩⟩,
  ⟨3,1,⟨17,⟨[(0,true),(1,false),(2,true),(3,false),(4,false),(5,false),(6,false),(7,false),(9,false),(11,false),(13,false),(14,false),(15,false),(16,false),(17,true),(19,false),(21,false),(23,false),(27,false),(29,false),(31,false),(33,false),(35,true),(37,false)],1045566⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(14,false),(16,false),(18,false),(20,true),(21,false),(22,false),(23,true),(24,false),(28,false),(30,false),(32,false),(34,true),(36,false),(38,false)],1045566⟩⟩⟩,
  ⟨3,1,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,true),(39,false)],56358⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,true),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,false),(36,false)],56358⟩⟩⟩,
  ⟨3,1,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,true),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,false),(39,false)],839520⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,false),(34,true),(36,false)],839520⟩⟩⟩,
  ⟨3,1,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,true),(21,true),(22,false),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,false),(39,false)],2474784⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,false),(32,true),(34,false),(36,false)],2474784⟩⟩⟩,
  ⟨3,1,⟨21,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,true),(17,false),(19,false),(20,true),(21,true),(22,false),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,false),(39,false)],392928⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,true),(28,false),(30,false),(32,true),(34,false),(36,false)],392928⟩⟩⟩,
  ⟨3,1,⟨21,⟨[(0,true),(1,false),(2,true),(3,false),(4,false),(7,false),(9,false),(10,false),(11,false),(12,false),(15,false),(17,false),(19,false),(20,false),(21,true),(22,false),(23,false),(24,false),(29,false),(31,true),(33,false),(35,false),(37,false),(39,false)],1045566⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,true),(16,true),(17,false),(18,false),(20,false),(22,false),(26,false),(28,false),(30,true),(32,false),(34,false),(36,false)],1045566⟩⟩⟩,
  ⟨3,2,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,false),(7,false),(9,true),(11,false),(13,false),(14,true),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],647112⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,true),(22,false),(23,false),(24,false),(34,false),(36,false),(37,false),(38,true),(39,true),(40,false)],647112⟩⟩⟩,
  ⟨3,2,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,true),(11,false),(13,false),(14,false),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],882504⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,true),(37,false),(38,true),(39,true),(40,false)],882504⟩⟩⟩,
  ⟨3,2,⟨27,⟨[(0,true),(1,false),(3,false),(5,false),(6,true),(7,false),(9,true),(11,true),(13,false),(14,false),(15,false),(17,false),(25,false),(26,false),(27,true),(28,false),(29,false),(31,false)],1575288⟩,⟨[(0,true),(2,false),(4,false),(6,false),(8,false),(10,false),(11,false),(12,false),(20,false),(22,false),(23,false),(24,false),(34,false),(36,true),(37,false),(38,true),(39,true),(40,true)],1575288⟩⟩⟩,
  ⟨3,2,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,true),(10,false),(11,false),(12,false),(21,false),(22,true),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],647112⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,true),(25,false),(26,true),(27,true),(28,false),(29,false),(30,false)],647112⟩⟩⟩,
  ⟨3,2,⟨39,⟨[(0,true),(3,false),(4,false),(7,false),(9,true),(10,true),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],882504⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,false),(25,false),(26,true),(27,true),(28,true),(29,false),(30,false)],882504⟩⟩⟩]
private def set3_108 : List Extra := [
  ⟨3,2,⟨39,⟨[(0,true),(3,false),(4,false),(7,true),(9,true),(10,true),(11,false),(12,false),(21,false),(22,false),(23,false),(24,false),(35,false),(36,false),(37,false),(38,false),(39,true),(40,false)],1575288⟩,⟨[(0,true),(1,false),(2,false),(5,false),(6,false),(7,false),(8,false),(10,false),(13,false),(14,false),(15,false),(16,false),(25,true),(26,true),(27,true),(28,true),(29,false),(30,false)],1575288⟩⟩⟩,
  ⟨3,3,⟨5,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,true),(29,false),(30,false),(31,true)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,false),(35,true),(36,false),(37,false),(38,false),(39,false),(40,false)],432960⟩⟩⟩,
  ⟨3,3,⟨5,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,true),(29,false),(30,false),(31,true)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,false),(35,true),(36,false),(37,false),(38,false),(39,false),(40,true)],432960⟩⟩⟩,
  ⟨3,3,⟨12,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,false),(35,true),(36,true),(37,false),(38,false),(39,false),(40,false)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,false),(26,false),(27,false),(28,false),(29,false),(30,false),(31,true)],432960⟩⟩⟩,
  ⟨3,3,⟨12,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,false),(9,false),(10,false),(11,false),(12,true),(20,false),(21,false),(22,false),(23,false),(24,false),(34,false),(35,true),(36,true),(37,false),(38,false),(39,false),(40,false)],432960⟩,⟨[(0,true),(1,false),(2,false),(3,false),(4,false),(5,true),(6,false),(7,false),(8,true),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(17,false),(25,true),(26,false),(27,false),(28,false),(29,false),(30,false),(31,true)],432960⟩⟩⟩]
def transfers3 : List Extra := [set3_0,set3_18,set3_36,set3_54,set3_72,set3_90,set3_108].flatten

def wall (v : Pt) : List Extra :=
  if v == (1, 0) then transfers0 else
  if v == (-1, 0) then transfers1 else
  if v == (0, 1) then transfers2 else
  if v == (0, -1) then transfers3 else
  []

end Broadcast.Board.EdgeCost
