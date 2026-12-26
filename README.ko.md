# ex(41; C₄) 계산 — 41꼭짓점 133변 C₄ 없는 그래프가 있는가

English version: [README.md](README.md).

작성: AI Assistant. 계산과 문서 작성에 AI Assistant를 사용함.

## 결론
41꼭짓점, 133변, 4-사이클이 없는 그래프는 없다: 모든 경우가 UNSAT (`code/check_all.py` → `ALL CASES UNSAT`).
따라서 ex(41; C₄) ≤ 132. 하한 132는 McKay의 표(n = 41에 "≥ 132")에 나온 알려진 값이고 이 작업에서 다시 만들지는
않았다. 둘을 합치면 ex(41; C₄) = 132.

## 쓰는 알려진 값
ex(38) = 117, ex(39) = 122, ex(40) = 127 (OEIS A006855, McKay의 계산). code/exvals.py, code/enc.py의 EX.

## 증명 구조
G를 41꼭짓점 133변 C₄ 없는 그래프라 하자 (NOTES.md 1절의 보조정리).
- 차수는 6, 7, 8 뿐. n₇ + 2n₈ = 20. 차수 8 꼭짓점의 이웃은 모두 차수 6.
- a = 차수 6 꼭짓점이 가진 차수 6 이웃 수의 최솟값.

| 경우 | 방법 | 기록 |
|---|---|---|
| 최대 차수 8, 차수 8 꼭짓점 ≥ 4개 | 차수 8 루트 조각 | runs/cubes/c019_cubes.jsonl |
| 최대 차수 8, 차수 8 ≤ 3개, K ≤ 2 | 차수 8 루트 + K 분할 | runs/cubes/c019_js_cubes.jsonl |
| 최대 차수 8, 차수 8 ≤ 3개, K ∈ {3,4}, a ≥ 1 | 차수 7 루트(F 최대 차수 8) 조각, 남은 것은 --amin 1 | runs/cubes/d8v_c0xx(_a1)_cubes.jsonl |
| 같은 경우, a = 0 | 차수 6 루트(code/d8_root.py) | runs/D8/d8r.jsonl |
| 최대 차수 7, 차수 7 이웃 ≤ 3 (k ≤ 3), a ≥ 2 | 차수 7 루트 구성 0~13·16, 13·16의 남은 조각은 --amin 2 | runs/cubes/, runs/n41e133_pass1.jsonl |
| 같은 k ≤ 3, a ≤ 1 | 차수 6 루트(code/d6_root.py --J 3) | runs/D6/d6_J3.jsonl |
| 최대 차수 7, k = 4 | 차수 7 루트 구성 14·15·17·18 (18의 남은 조각은 --amin 1) | runs/cubes/c01x(_a1)_cubes.jsonl |
| 최대 차수 7, a = 0 (구성 18 보충) | 차수 6 루트(d6_root.py --J 4, a = 0 구성; 구성 2는 --jex) | runs/D6/d6_J4.jsonl |
| 위 표의 어려운 조각 18개 | 미리보기 분할(code/cc.py) + 빠짐없음 검사(code/cc_check.py) | runs/cc/verified.jsonl, runs/cc/*.jsonl |

K = 차수 7 꼭짓점이 가진 차수 7 이웃 수의 최댓값. 루트 선택 규칙과 각 인코딩은 NOTES.md 2~6절.

## 검증 방법
- `python3 code/check_all.py`: 각 경우가 기대하는 조각 목록을 같은 코드로 다시 만들고, 기록에서 모두 UNSAT인지 확인.
  끝에 `ALL CASES UNSAT`가 나오면 빠진 경우가 없다.
- 인코딩 점검: 작은 n의 알려진 극대 그래프, 독립 생성기로 만든 그래프(수백 개)를 인코딩이 받아들이는지 확인
  (NOTES.md 4절, 6.3절).
- 어려운 조각 18개는 F 안의 변 변수로 미리보기 분할해 하위 조각마다 kissat로 풀었고, 조각 CNF에 모든 잎의 부정을
  더한 식이 UNSAT인지 따로 확인했다(빠짐없음). 결과는 runs/cc/verified.jsonl(조각 CNF의 SHA-256 포함).
- DRAT 인증서: 방식 9가지(차수 6 루트 J=3·J=4 --jex, 차수 6·8 루트, 차수 7·8 루트 조각 여러 구성, 분할 잎)에서
  표본 18개를 kissat --no-binary로 증명을 만들고 drat-trim으로 모두 VERIFIED (runs/drat/summary.jsonl).
  증명 파일은 커서 넣지 않았고, 같은 명령으로 다시 만들 수 있다(NOTES.md 6.7).

## 다시 돌리기
도구: kissat, cadical, drat-trim (~/tools), python-sat. 드라이버 스크립트는 code/driver_*.sh.

## 상태 (2026-12-25)
- 모든 경우 완료: `runs/check_all.out`의 마지막 줄 `ALL CASES UNSAT`.
- 어려운 조각 18개는 미리보기 분할로 끝냈고 모두 빠짐없음 검사 통과(runs/cc/verified.jsonl).
- DRAT 표본 18개 모두 drat-trim VERIFIED(runs/drat/summary.jsonl).
- 한계: 증명 전체의 DRAT는 만들지 않았다(조각 수십만 개). 신뢰의 근거는 같은 코드로 다시 만든 조각 목록 대조,
  인코딩의 독립 생성기 검증, DRAT 표본이다.
