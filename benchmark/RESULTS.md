# Benchmark results

Columns: automata, states and transitions of the original system; nesting links and depth; upper bound of the
number of product states (product of the numbers of states); states and transitions of the product after each
multiplication step; applicability of stage 1 (automatic / manual: first-reaction cases to confirm); equivalence
of the product and the original system on ALL input sequences (every reachable pair of states, every event, every
combination of the conditions the guards ask for); time of the multiplication and of this exact check.

| system | aut. | states | trans. | nest. links | depth | upper bound | product states by step | product trans. | stage 1 | equivalent | mult., s | check, s |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| diesel_generator | 9 | 40 | 109 | 18 | 3 | 388800 | 3 → 17 → 59 → 29 → 25 → 11 → 41 → 57 → 129 | 3642 | manual | yes | 1.2 | 0.4 |
| game | 3 | 13 | 25 | 1 | 1 | 80 | 5 → 6 → 9 | 19 | automatic | yes | 0.1 | 0.0 |
| game_incorrect | 3 | 12 | 24 | 1 | 1 | 60 | 5 → 13 → 52 | 184 | manual | yes | 0.1 | 0.0 |
| game_jackpot | 5 | 16 | 33 | 5 | 2 | 160 | 5 → 6 → 8 → 9 → 9 | 25 | manual | yes | 0.1 | 0.0 |
| atm/Model_ATM | 3 | 33 | 148 | 5 | 2 | 616 | 22 → 136 → 262 | 1164 | manual | yes | 0.3 | 0.0 |
| bankomat/Model_Bankomat | 2 | 20 | 47 | 3 | 1 | 84 | 14 → 73 | 187 | automatic | yes | 0.1 | 0.0 |
| blackjack/Blackjack | 2 | 12 | 123 | 1 | 1 | 27 | 3 → 19 | 129 | automatic | yes | 0.1 | 0.0 |
| camera/camera | 5 | 17 | 67 | 4 | 2 | 300 | 5 → 25 → 75 → 150 → 300 | 1556 | manual | yes | 0.2 | 0.1 |
| daplayer/Daplayer | 2 | 10 | 50 | 1 | 1 | 24 | 4 → 24 | 166 | automatic | yes | 0.1 | 0.0 |
| la_redada/CarModel2 | 2 | 7 | 16 | 1 | 1 | 10 | 5 → 10 | 28 | manual | yes | 0.1 | 0.0 |
| la_redada/CarModel3 | 2 | 8 | 21 | 1 | 1 | 15 | 5 → 15 | 45 | manual | yes | 0.1 | 0.0 |
| la_redada/CarModel4 | 2 | 11 | 34 | 1 | 1 | 30 | 5 → 30 | 145 | manual | yes | 0.1 | 0.0 |
| la_redada/GameModel | 3 | 11 | 27 | 2 | 2 | 40 | 5 → 20 → 40 | 128 | automatic | yes | 0.1 | 0.0 |
| plates/Core | 2 | 8 | 19 | 1 | 1 | 16 | 4 → 13 | 35 | automatic | yes | 0.1 | 0.0 |
| plates/FlyingPlate | 5 | 13 | 71 | 4 | 2 | 72 | 3 → 6 → 19 → 31 → 31 | 145 | manual | yes | 0.1 | 0.0 |
| poker/pokerMachine | 3 | 11 | 114 | 2 | 1 | 21 | 3 → 17 → 17 | 258 | automatic | yes | 0.2 | 0.0 |
| svetofor/Svet | 3 | 14 | 36 | 2 | 1 | 30 | 1 → 10 → 30 | 426 | automatic | yes | 0.2 | 0.0 |
| tracklayer/Tracklayer | 2 | 11 | 36 | 1 | 1 | 28 | 4 → 28 | 70 | manual | yes | 0.1 | 0.0 |
| uniwaschingmaschine/LinenReservoirProcessor | 2 | 5 | 20 | 1 | 1 | 6 | 2 → 6 | 24 | automatic | yes | 0.1 | 0.0 |
| uniwaschingmaschine/UniWashingMachine | 2 | 9 | 54 | 1 | 1 | 18 | 3 → 18 | 235 | automatic | yes | 0.1 | 0.0 |
| vending/vending-machine | 2 | 6 | 15 | 1 | 1 | 8 | 2 → 8 | 33 | automatic | yes | 0.1 | 0.0 |
| bilets/FahrTicketKasse | 1 | 6 | 13 | 0 | 0 | 6 | 6 | 13 | automatic | yes | 0.0 | 0.0 |
| evolution/BugModel | 1 | 8 | 20 | 0 | 0 | 8 | 8 | 20 | automatic | yes | 0.0 | 0.0 |
| evolution/ScreenModel | 1 | 3 | 10 | 0 | 0 | 3 | 3 | 10 | automatic | yes | 0.0 | 0.0 |
| ihouse/doorlock | 1 | 6 | 13 | 0 | 0 | 6 | 6 | 13 | automatic | yes | 0.0 | 0.0 |
| ihouse/exsensor | 1 | 2 | 3 | 0 | 0 | 2 | 2 | 3 | automatic | yes | 0.0 | 0.0 |
| ihouse/firealarm | 1 | 5 | 9 | 0 | 0 | 5 | 5 | 9 | automatic | yes | 0.0 | 0.0 |
| ihouse/powercontrol | 1 | 4 | 9 | 0 | 0 | 4 | 4 | 9 | automatic | yes | 0.0 | 0.0 |
| ihouse/ventilation | 1 | 4 | 7 | 0 | 0 | 4 | 4 | 7 | automatic | yes | 0.0 | 0.0 |
| la_redada/CarModel1 | 1 | 5 | 13 | 0 | 0 | 5 | 5 | 13 | automatic | yes | 0.0 | 0.0 |
| lamport/Server | 1 | 2 | 6 | 0 | 0 | 2 | 2 | 6 | automatic | yes | 0.0 | 0.0 |
| model-traversing/core | 1 | 4 | 15 | 0 | 0 | 4 | 4 | 15 | automatic | yes | 0.0 | 0.0 |
| nfs/ClientModel | 1 | 6 | 26 | 0 | 0 | 6 | 6 | 26 | automatic | yes | 0.0 | 0.0 |
| nfs/ServerModel | 1 | 5 | 18 | 0 | 0 | 5 | 5 | 18 | automatic | yes | 0.0 | 0.0 |
| parking/ParkingModel | 1 | 9 | 13 | 0 | 0 | 9 | 9 | 13 | automatic | yes | 0.0 | 0.0 |
| umlift/LiftModel | 1 | 8 | 14 | 0 | 0 | 8 | 8 | 14 | automatic | yes | 0.0 | 0.0 |
| uniwaschingmaschine/WashingachineModel | 1 | 3 | 3 | 0 | 0 | 3 | 3 | 3 | automatic | yes | 0.0 | 0.0 |

Systems: 37, with nested automata: 21. Multiplied: 37, equivalent: 37. Stage 1: automatic 27, manual 10.
