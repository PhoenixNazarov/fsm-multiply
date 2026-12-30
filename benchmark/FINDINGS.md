# What the product tells about the systems

Made by `benchmark/findings.sh` (`src/Findings.kt`). Columns:

* **upper** – the product of the numbers of states; **H** – the largest size a system can have if no nested automaton
  remembers its state while it sleeps (the sum over the states of a parent of the products over the automata nested
  in the state);
* **P** – reachable combinations of states (states of the product); **K** – the same when every sleeping automaton
  is put to its start state; **M** – states of the minimal automaton;
* **memory** – nested automata that sleep in different states: *harmless* if this never changes the behaviour,
  *seen* if some input sequence shows the difference (the program prints a shortest one);
* **never fire** – transitions of the original automata that fire in no reachable case; **never entered** – states;
* **no exit** – combinations that cannot be left (final states of UniMod models are among them).

Always K <= H, K <= P, M <= P. Without memory P = K. If no memory is seen, M <= K.
`diesel_source` (12 558 combinations, 59 million cases) is not in the table: it takes too long as a whole;
`diesel_reduced` is equivalent to it.

| system | aut. | upper | H | P | K | M | P/K | harmless memory | seen memory | never fire | never entered | no exit |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| diesel_corrected | 9 | 388800 | 4482 | 619 | 619 | 619 | 1.0 |  |  | 16 of 180 | 0 | 0 |
| diesel_generator | 9 | 388800 | 4482 | 129 | 66 | 115 | 2.0 |  | A0, A7, A71, A72 | 79 of 109 | 18 | 0 |
| diesel_reduced | 9 | 388800 | 4482 | 1760 | 931 | 1760 | 1.9 |  | A3 | 16 of 180 | 0 | 0 |
| game | 3 | 80 | 32 | 9 | 9 | 9 | 1.0 |  |  | 0 of 25 | 0 | 0 |
| game_incorrect | 3 | 60 | 24 | 52 | 22 | 35 | 2.4 |  | A2 | 0 of 24 | 0 | 2 |
| game_jackpot | 5 | 160 | 48 | 9 | 8 | 9 | 1.1 |  | A3 | 0 of 33 | 0 | 0 |
| unimod__atm__Model_ATM | 3 | 616 | 58 | 262 | 58 | 100 | 4.5 |  | AServer, Ahsm | 0 of 148 | 0 | 11 |
| unimod__bankomat__Model_Bankomat | 2 | 84 | 29 | 73 | 29 | 37 | 2.5 |  | AServer | 0 of 47 | 0 | 5 |
| unimod__bilets__FahrTicketKasse | 1 | 6 | 6 | 6 | 6 | 6 | 1.0 |  |  | 0 of 13 | 0 | 1 |
| unimod__blackjack__Blackjack | 2 | 27 | 11 | 19 | 11 | 10 | 1.7 | A2 |  | 0 of 123 | 0 | 9 |
| unimod__camera__camera | 5 | 300 | 13 | 300 | 13 | 241 | 23.1 |  | A1, A2, A3, A4 | 0 of 67 | 0 | 60 |
| unimod__daplayer__Daplayer | 2 | 24 | 9 | 24 | 9 | 19 | 2.7 |  | A1 | 0 of 50 | 0 | 6 |
| unimod__evolution__BugModel | 1 | 8 | 8 | 8 | 8 | 8 | 1.0 |  |  | 0 of 20 | 0 | 1 |
| unimod__evolution__ScreenModel | 1 | 3 | 3 | 3 | 3 | 3 | 1.0 |  |  | 0 of 10 | 0 | 1 |
| unimod__ihouse__doorlock | 1 | 6 | 6 | 6 | 6 | 6 | 1.0 |  |  | 0 of 13 | 0 | 1 |
| unimod__ihouse__exsensor | 1 | 2 | 2 | 2 | 2 | 2 | 1.0 |  |  | 0 of 3 | 0 | 1 |
| unimod__ihouse__firealarm | 1 | 5 | 5 | 5 | 5 | 5 | 1.0 |  |  | 0 of 9 | 0 | 1 |
| unimod__ihouse__powercontrol | 1 | 4 | 4 | 4 | 4 | 4 | 1.0 |  |  | 0 of 9 | 0 | 1 |
| unimod__ihouse__ventilation | 1 | 4 | 4 | 4 | 4 | 4 | 1.0 |  |  | 0 of 7 | 0 | 1 |
| unimod__la_redada__CarModel1 | 1 | 5 | 5 | 5 | 5 | 5 | 1.0 |  |  | 0 of 13 | 0 | 0 |
| unimod__la_redada__CarModel2 | 2 | 10 | 6 | 10 | 6 | 5 | 1.7 | A2 |  | 0 of 16 | 0 | 0 |
| unimod__la_redada__CarModel3 | 2 | 15 | 7 | 15 | 7 | 5 | 2.1 | A2 |  | 0 of 21 | 0 | 0 |
| unimod__la_redada__CarModel4 | 2 | 30 | 10 | 30 | 10 | 30 | 3.0 |  | A2 | 0 of 34 | 0 | 0 |
| unimod__la_redada__GameModel | 3 | 40 | 9 | 40 | 9 | 33 | 4.4 |  | A2, A3 | 0 of 27 | 0 | 8 |
| unimod__lamport__Server | 1 | 2 | 2 | 2 | 2 | 2 | 1.0 |  |  | 0 of 6 | 0 | 0 |
| unimod__model-traversing__core | 1 | 4 | 4 | 4 | 4 | 4 | 1.0 |  |  | 0 of 15 | 0 | 1 |
| unimod__nfs__ClientModel | 1 | 6 | 6 | 6 | 6 | 6 | 1.0 |  |  | 0 of 26 | 0 | 1 |
| unimod__nfs__ServerModel | 1 | 5 | 5 | 5 | 5 | 5 | 1.0 |  |  | 0 of 18 | 0 | 1 |
| unimod__parking__ParkingModel | 1 | 9 | 9 | 9 | 9 | 7 | 1.0 |  |  | 0 of 13 | 0 | 1 |
| unimod__plates__Core | 2 | 16 | 7 | 13 | 7 | 11 | 1.9 |  | A2 | 0 of 19 | 0 | 3 |
| unimod__plates__FlyingPlate | 5 | 72 | 14 | 31 | 13 | 10 | 2.4 | AL, AR, A1 |  | 0 of 71 | 0 | 20 |
| unimod__poker__pokerMachine | 3 | 21 | 9 | 17 | 9 | 16 | 1.9 |  | A2 | 0 of 114 | 0 | 0 |
| unimod__svetofor__Svet | 3 | 30 | 30 | 30 | 30 | 27 | 1.0 |  |  | 0 of 36 | 0 | 0 |
| unimod__tracklayer__Tracklayer | 2 | 28 | 10 | 28 | 10 | 22 | 2.8 |  | A2 | 0 of 36 | 0 | 7 |
| unimod__umlift__LiftModel | 1 | 8 | 8 | 8 | 8 | 8 | 1.0 |  |  | 0 of 14 | 0 | 1 |
| unimod__uniwaschingmaschine__LinenReservoirProcessor | 2 | 6 | 4 | 6 | 4 | 6 | 1.5 |  | LinenLoadingMachine | 0 of 20 | 0 | 0 |
| unimod__uniwaschingmaschine__UniWashingMachine | 2 | 18 | 8 | 18 | 8 | 18 | 2.2 |  | ActivWashingMachine | 0 of 54 | 0 | 0 |
| unimod__uniwaschingmaschine__WashingachineModel | 1 | 3 | 3 | 3 | 3 | 1 | 1.0 |  |  | 0 of 3 | 0 | 1 |
| unimod__vending__vending-machine | 2 | 8 | 5 | 8 | 5 | 5 | 1.6 | A2 |  | 0 of 15 | 0 | 4 |

Systems of several automata with all numbers: 23. No memory of sleeping automata: 3. Only harmless memory: 5. Memory that is seen: 15.
