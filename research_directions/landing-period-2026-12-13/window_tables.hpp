// Input tables only. The two programs implement different recursions.
// Default: PERIOD.md. Use -DVISITS=23 or -DVISITS=98 for the other plans.
#pragma once
#ifndef VISITS
#define VISITS 96
#endif

#if VISITS == 23
constexpr int max_skips = 6;
constexpr int budget[] = {
    26400, 28000, 30000, 32755, 36580, 41872, 49918, 63157, 85000,
    119841, 175101, 263364, 403206, 625119, 976902
};
#elif VISITS == 96
constexpr int max_skips = 8;
constexpr int budget[] = {
    72250, 76250, 81000, 87435, 97635, 113802, 139427,
    180042, 244417, 346451, 508175, 764508, 1170796
};
#elif VISITS == 98
constexpr int max_skips = 8;
constexpr int budget[] = {
    71500, 75000, 79580, 85000, 91100, 99350, 110000, 126740, 154000,
    197860, 268000, 379900, 557670, 840000, 1287920, 1997950, 3123600
};
#else
#error "Unknown VISITS plan"
#endif

constexpr int K = int(sizeof(budget)/sizeof(budget[0])) - 1;
